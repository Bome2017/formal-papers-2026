module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nur Mohammad Sanfui, Supriyo Dutta,
   "Quantum State Routing and Perfect State Transfer on Signed Graphs under Environmental
   Noise", arXiv:2609.39890 (v1), https://arxiv.org/abs/2609.39890v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39890.GluedTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Glued Signed Tree Examples, Spectral Mode Analysis, and Subtree Fault Tolerance

Concrete rooted glued signed tree examples, exact invariant-subspace analysis of parameter
dependence on `α`, larger complete binary glued trees, and subtree-pruning fault tolerance
(`arXiv:2609.39890v1`, Section 4, Example 1 and Observations 1–4).

## Main declarations

- `Papers.arxiv_2609_39890.example1HalfTree`,
  `Papers.arxiv_2609_39890.example1HalfTree_isAlternatingUniformSignedTree`,
  `Papers.arxiv_2609_39890.fig2GluedGraph`, `Papers.arxiv_2609_39890.fig2GluedIso`,
  `Papers.arxiv_2609_39890.fig2GluedIso_sign`: Example 1 seven-vertex half-tree, explicit
  ten-vertex glued signed graph of Figure 2(c), and sign-preserving graph isomorphism onto
  `gluedSignedTree example1HalfTree 0`.
- `Papers.arxiv_2609_39890.fig2GluedGraph_dist_roots`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_hasPST_periodic`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_hasPST_iff`: Observation 2 root distance `4` and
  exact characterization `HasPST (1 / 2) 0 7 t ↔ t % 8 = 4`.
- `Papers.arxiv_2609_39890.fig2GluedGraph_stateFidelity_four`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_hasPST_four_iff`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_stateFidelity_four_gt_99_of_mem_Icc`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_szegedyWalk_quarter_pow_twelve`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_stateFidelity_quarter_le`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_not_admitsPST_quarter`,
  `Papers.arxiv_2609_39890.fig2GluedGraph_hasPST_eight_sqrt2`: Observation 1 and Figure 2(d)
  exact arrival-time formula `16 * α^2 * (1 - α)^2`, period-`12` all-time counterexample at
  `α = 1 / 4` (`F ≤ 9 / 16 < 2 / 3 < 99 / 100`), and higher-harmonic PST at `t = 8` for
  `α = (2 + √2) / 4`.
- `Papers.arxiv_2609_39890.fig3HalfTreeA`,
  `Papers.arxiv_2609_39890.fig3HalfTreeA_isAlternatingUniformSignedTree`,
  `Papers.arxiv_2609_39890.fig3HalfTreeA_dist_roots`,
  `Papers.arxiv_2609_39890.fig3HalfTreeA_hasPST_periodic`: Observation 3 fifteen-vertex
  depth-`3` complete binary glued tree with root distance `6` and PST at `t = 12 * k + 6`.
- `Papers.arxiv_2609_39890.prunedHalfTree`, `Papers.arxiv_2609_39890.prunedRoot`,
  `Papers.arxiv_2609_39890.prunedHalfTree_isAlternatingUniformSignedTree`,
  `Papers.arxiv_2609_39890.prunedHalfTree_dist_roots`,
  `Papers.arxiv_2609_39890.prunedHalfTree_hasPST_roots`,
  `Papers.arxiv_2609_39890.prunedHalfTree_hasPST_roots_periodic`,
  `Papers.arxiv_2609_39890.fig3TreeBHalfTree`, `Papers.arxiv_2609_39890.fig3TreeCHalfTree`:
  Observation 4 general subtree-pruning fault-tolerance theorem and instantiations on Figures 3(c)
  and 3(e).

## Source correspondence

Corresponds to `Glued_Tree.tex` (`arXiv:2609.39890v1`), Section 4:
- `Glued_Tree.tex:403–537` (Example 1): `example1HalfTree`, `fig2GluedGraph`,
  `fig2GluedIso`.
- `Glued_Tree.tex:527, 540–546` (Observations 1–2, Figure 2(d)–(e)):
  `fig2GluedGraph_dist_roots`, `fig2GluedGraph_hasPST_periodic`, `fig2GluedGraph_hasPST_iff`,
  `fig2GluedGraph_stateFidelity_four`, `fig2GluedGraph_hasPST_four_iff`,
  `fig2GluedGraph_stateFidelity_four_gt_99_of_mem_Icc`,
  `fig2GluedGraph_stateFidelity_quarter_le`, `fig2GluedGraph_hasPST_eight_sqrt2`.
- `Glued_Tree.tex:550–838` (Observations 3–4): `fig3HalfTreeA`, `prunedHalfTree`,
  `prunedHalfTree_isAlternatingUniformSignedTree`, `fig3TreeBHalfTree`, `fig3TreeCHalfTree`.

## Formalization Notes

Observation 1 (`Glued_Tree.tex:540–542`) states that for every `α ∈ (0, 1)` the state-transfer
fidelity between `0` and `7` on `fig2GluedGraph` exceeds `0.99`, and the caption of Figure 2(d)
(`Glued_Tree.tex:527`) states that the maximum fidelity exceeds `2 / 3` on `(0, 1)` with PST only
at `α = 0.5`. At `α = 1 / 4 ∈ (0, 1)`, `(U_{1/4})^{12} |0⟩ = |0⟩` and the fidelity across all
`t : ℕ` belongs to `{0, 9 / 16}`, never exceeding `9 / 16 = 0.5625 < 2 / 3 < 0.99`; moreover, at
`t = 8`, `α = (2 + √2) / 4 ≠ 1 / 2` achieves exact unit-fidelity PST, while at ballistic arrival
time `t = 4` we have `F(4; α) = 16 α^2 (1 - α)^2`, which equals `1` solely at `α = 1 / 2` and
exceeds `0.99` on `[93 / 200, 107 / 200]`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39890

open Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Private Helpers: Parent-Pointer Finite Trees and Sign-Preserving Isomorphisms -/

section PrivateHelpers

/-- Alternating level-sign profile `(+, -, +, -, ...)` starting with `.pos` at child depth `1`. -/
def alternatingLevelSign (k : ℕ) : Graph.Sign :=
  if k % 2 = 1 then .pos else .neg

theorem alternatingLevelSign_def (k : ℕ) :
    alternatingLevelSign k = if k % 2 = 1 then .pos else .neg := by rfl

@[simp] theorem alternatingLevelSign_ne_succ (k : ℕ) :
    alternatingLevelSign (k + 1) ≠ alternatingLevelSign k := by
  rw [alternatingLevelSign_def, alternatingLevelSign_def]
  by_cases hk : k % 2 = 1
  · have hk' : (k + 1) % 2 ≠ 1 := by omega
    simp [hk, hk']
  · have hk' : (k + 1) % 2 = 1 := by omega
    simp [hk, hk']

private theorem isTree_of_decreasing_parent {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (par : Fin n → Fin n)
    (hpar : ∀ u : Fin n, u ≠ 0 → (par u).val < u.val ∧ G.Adj (par u) u)
    (hcard : G.edgeFinset.card + 1 = n) : G.IsTree := by
  have hreach : ∀ k : ℕ, ∀ u : Fin n, u.val = k → G.Reachable 0 u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u huk
      by_cases hu0 : u = 0
      · subst hu0; exact Reachable.refl 0
      · obtain ⟨hlt, hadj⟩ := hpar u hu0
        exact (ih (par u).val (huk ▸ hlt) (par u) rfl).trans hadj.reachable
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ (hreach u.val u rfl).symm.trans (hreach v.val v rfl)
      nonempty := ⟨0⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [← G.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact hcard

private theorem dist_and_isChild_of_decreasing_parent {n : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} (hT : G.IsTree) (par : Fin n → Fin n) (dep : Fin n → ℕ)
    (hdep0 : dep 0 = 0)
    (hpar : ∀ u : Fin n, u ≠ 0 →
      (par u).val < u.val ∧ G.Adj (par u) u ∧ dep u = dep (par u) + 1) :
    (∀ u : Fin n, G.dist 0 u = dep u) ∧
      (∀ u v : Fin n, hT.IsChild 0 u v ↔ v ≠ 0 ∧ u = par v) := by
  have hmain : ∀ k : ℕ, ∀ u : Fin n, u.val = k →
      G.dist 0 u = dep u ∧ (u ≠ 0 → hT.IsChild 0 (par u) u) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u huk
      by_cases hu0 : u = 0
      · subst hu0
        exact ⟨G.dist_self.trans hdep0.symm, fun h ↦ False.elim (h rfl)⟩
      · obtain ⟨hlt, hadj, hdep⟩ := hpar u hu0
        obtain ⟨hp_dist, hp_child⟩ := ih (par u).val (huk ▸ hlt) (par u) rfl
        rcases (hT.adj_iff_isChild_or_isChild (o := 0)).mp hadj with hc | hc_rev
        · refine ⟨?_, fun _ ↦ hc⟩
          rw [(hT.isChild_iff_adj_and_dist_eq.mp hc).2, hp_dist, hdep]
        · exfalso
          have hp_ne : par u ≠ 0 := hc_rev.ne_root
          have hueq : u = par (par u) := hc_rev.unique_parent (hp_child hp_ne)
          have hlt2 := (hpar (par u) hp_ne).1
          have huval : u.val = (par (par u)).val := congrArg Fin.val hueq
          omega
  refine ⟨fun u ↦ (hmain u.val u rfl).1, fun u v ↦ ?_⟩
  refine ⟨fun hc ↦ ⟨hc.ne_root, hc.unique_parent ((hmain v.val v rfl).2 hc.ne_root)⟩, ?_⟩
  rintro ⟨hv, rfl⟩
  exact (hmain v.val v rfl).2 hv

private theorem iso_dist_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (u v : V₁) : G₂.dist (φ u) (φ v) = G₁.dist u v := by
  by_cases hr : G₁.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle1 : G₂.dist (φ u) (φ v) ≤ G₁.dist u v :=
      (SimpleGraph.dist_le (p.map φ.toHom)).trans_eq (by rw [Walk.length_map, hp])
    have hr₂ : G₂.Reachable (φ u) (φ v) := (p.map φ.toHom).reachable
    obtain ⟨q, hq⟩ := hr₂.exists_walk_length_eq_dist
    let hq' : G₁.Walk u v :=
      (q.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)
    have hle2 : G₁.dist u v ≤ G₂.dist (φ u) (φ v) :=
      (SimpleGraph.dist_le hq').trans_eq (by rw [Walk.length_copy, Walk.length_map, hq])
    exact le_antisymm hle1 hle2
  · have hr₂ : ¬ G₂.Reachable (φ u) (φ v) := fun ⟨q⟩ ↦
      hr ⟨(q.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr₂]

private theorem iso_degree_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂) (u : V₁) :
    G₂.degree (φ u) = G₁.degree u := by
  classical
  rw [← G₂.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
  exact (Finset.card_bij (fun v _ ↦ φ v)
    (fun v hv ↦ (mem_neighborFinset _ _ _).mpr
      (φ.map_adj_iff.mpr ((mem_neighborFinset _ _ _).mp hv)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun w hw ↦ ⟨φ.symm w, (mem_neighborFinset _ _ _).mpr
      (φ.map_adj_iff.mp (by simpa using (mem_neighborFinset _ _ _).mp hw)),
      φ.apply_symm_apply w⟩)).symm

private theorem hasPST_map_iso_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {S₁ : SignedSimpleGraph V₁} {S₂ : SignedSimpleGraph V₂}
    [DecidableRel S₁.graph.Adj] [DecidableRel S₂.graph.Adj] (φ : S₁.graph ≃g S₂.graph)
    (hsign : ∀ u v : V₁, S₁.graph.Adj u v → S₂.sign s(φ u, φ v) = S₁.sign s(u, v))
    (α : ℝ) (u v : V₁) (t : ℕ) :
    S₂.HasPST α (φ u) (φ v) t ↔ S₁.HasPST α u v t := by
  rw [S₂.hasPST_iff, S₁.hasPST_iff, iso_degree_eq φ u, iso_degree_eq φ v]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun z ↦
    and_congr_right fun _ ↦ ?_
  rw [← vertexState_comp_isoDartEquiv_symm φ u, ← vertexState_comp_isoDartEquiv_symm φ v]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext e
    have he := congrFun h (isoDartEquiv φ e)
    rwa [szegedyWalk_pow_mulVec_comp_iso φ hsign α t (S₁.vertexState u) e,
      Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply] at he
  · ext f
    obtain ⟨e, rfl⟩ := (isoDartEquiv φ).surjective f
    rw [szegedyWalk_pow_mulVec_comp_iso φ hsign α t (S₁.vertexState u) e, h,
      Pi.smul_apply, Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply]

end PrivateHelpers

/-! ### Section 4, Example 1: Seven-Vertex Half-Tree and Ten-Vertex Glued Signed Graph -/

section Example1

/-- Edge finset of the seven-vertex rooted binary tree of Example 1 (`fig:original_tree`). -/
def example1HalfEdgeFinset : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6)}

theorem example1HalfEdgeFinset_def :
    example1HalfEdgeFinset = {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6)} := by rfl

/-- Seven-vertex rooted signed binary tree of Example 1 (`fig:original_tree`) with root `0`,
positive level-`1` edges `{0, 1}`, `{0, 2}`, and negative level-`2` edges `{1, 3}`, `{1, 4}`,
`{2, 5}`, `{2, 6}`. -/
def example1HalfTree : SignedSimpleGraph (Fin 7) where
  graph := SimpleGraph.fromEdgeSet (example1HalfEdgeFinset : Set (Sym2 (Fin 7)))
  sign e := if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 7))) then .pos else .neg

theorem example1HalfTree_def :
    example1HalfTree =
      ⟨SimpleGraph.fromEdgeSet (example1HalfEdgeFinset : Set (Sym2 (Fin 7))),
        fun e ↦ if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 7))) then .pos else .neg⟩ := by
  rfl

@[simp]
theorem example1HalfTree_adj_iff (u v : Fin 7) :
    example1HalfTree.graph.Adj u v ↔
      s(u, v) ∈ example1HalfEdgeFinset ∧ u ≠ v := by
  simp [example1HalfTree, SimpleGraph.fromEdgeSet_adj]

@[simp]
theorem example1HalfTree_sign (e : Sym2 (Fin 7)) :
    example1HalfTree.sign e =
      if e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 7))) then .pos else .neg := by rfl

/-- Decidable adjacency on `example1HalfTree.graph`. -/
instance instDecidableRelExample1HalfTreeAdj : DecidableRel example1HalfTree.graph.Adj :=
  fun u v ↦ decidable_of_iff _ (example1HalfTree_adj_iff u v).symm

private def example1Parent (u : Fin 7) : Fin 7 := ⟨(u.val - 1) / 2, by omega⟩

private def example1Depth (u : Fin 7) : ℕ :=
  if u = 0 then 0 else if u.val ≤ 2 then 1 else 2

private theorem example1HalfTree_edgeFinset_card :
    example1HalfTree.graph.edgeFinset.card = 6 := by
  have hedge : example1HalfTree.graph.edgeFinset = example1HalfEdgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, example1HalfTree_adj_iff]
      revert u v; decide
  rw [hedge]; decide

/-- `example1HalfTree` is a depth-`2` alternating uniform rooted signed tree rooted at `0`. -/
theorem example1HalfTree_isAlternatingUniformSignedTree :
    IsAlternatingUniformSignedTree example1HalfTree 0 2 alternatingLevelSign := by
  have hpar : ∀ u : Fin 7, u ≠ 0 →
      (example1Parent u).val < u.val ∧ example1HalfTree.graph.Adj (example1Parent u) u ∧
        example1Depth u = example1Depth (example1Parent u) + 1 := by
    intro u; simp only [example1HalfTree_adj_iff]; revert u; decide
  have hT : example1HalfTree.graph.IsTree := isTree_of_decreasing_parent example1HalfTree.graph
    example1Parent (fun u hu ↦ ⟨(hpar u hu).1, (hpar u hu).2.1⟩)
    (by rw [example1HalfTree_edgeFinset_card])
  obtain ⟨hdist, hchild⟩ :=
    dist_and_isChild_of_decreasing_parent hT example1Parent example1Depth rfl hpar
  refine
    { isTree := hT
      depth_pos := by omega
      exists_rootedLeaf := ⟨3, isRootedLeaf_iff_degree_eq_one.mpr (by decide)⟩
      dist_eq_of_isRootedLeaf := fun v hv ↦ by
        rw [hdist v]
        have hv' := isRootedLeaf_iff_degree_eq_one.mp hv
        revert v hv'; decide
      sign_eq_levelSign := fun u v hcv ↦ by
        obtain ⟨hv, rfl⟩ := (hchild u v).mp hcv
        clear hcv
        rw [hdist v, example1HalfTree_sign, alternatingLevelSign_def]
        revert v hv; decide
      levelSign_ne := fun k _ _ ↦ alternatingLevelSign_ne_succ k }

/-- Edge finset of the explicit ten-vertex rooted glued signed graph of Figure 2(c)
(`fig:glued_tree_leaf_identification`), identifying leaf pairs `(3, 10)`, `(4, 11)`, `(5, 12)`,
`(6, 13)` as vertices `3, 4, 5, 6` with roots `0` and `7`. -/
def fig2GluedEdgeFinset : Finset (Sym2 (Fin 10)) :=
  {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6),
   s(7, 8), s(7, 9), s(8, 3), s(8, 4), s(9, 5), s(9, 6)}

/-- Explicit ten-vertex rooted glued signed graph of Example 1, Figure 2(c)
(`fig:glued_tree_leaf_identification`), with roots `0` and `7`, positive edges `{0, 1}`, `{0, 2}`,
`{7, 8}`, `{7, 9}`, and negative leaf-incident edges. -/
def fig2GluedGraph : SignedSimpleGraph (Fin 10) where
  graph := SimpleGraph.fromEdgeSet (fig2GluedEdgeFinset : Set (Sym2 (Fin 10)))
  sign e := if e ∈ ({s(0, 1), s(0, 2), s(7, 8), s(7, 9)} : Finset (Sym2 (Fin 10)))
    then .pos else .neg

theorem fig2GluedGraph_def :
    fig2GluedGraph =
      ⟨SimpleGraph.fromEdgeSet (fig2GluedEdgeFinset : Set (Sym2 (Fin 10))),
        fun e ↦ if e ∈ ({s(0, 1), s(0, 2), s(7, 8), s(7, 9)} : Finset (Sym2 (Fin 10)))
          then .pos else .neg⟩ := by rfl

@[simp]
theorem fig2GluedGraph_adj_iff (u v : Fin 10) :
    fig2GluedGraph.graph.Adj u v ↔ s(u, v) ∈ fig2GluedEdgeFinset ∧ u ≠ v := by
  simp [fig2GluedGraph, SimpleGraph.fromEdgeSet_adj]

@[simp]
theorem fig2GluedGraph_sign (e : Sym2 (Fin 10)) :
    fig2GluedGraph.sign e =
      if e ∈ ({s(0, 1), s(0, 2), s(7, 8), s(7, 9)} : Finset (Sym2 (Fin 10)))
        then .pos else .neg := by rfl

/-- Decidable adjacency on `fig2GluedGraph.graph`. -/
instance instDecidableRelFig2GluedGraphAdj : DecidableRel fig2GluedGraph.graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig2GluedGraph_adj_iff u v).symm

private theorem example1_not_isRootedLeaf_zero : ¬ IsRootedLeaf example1HalfTree.graph 0 0 :=
  not_isRootedLeaf_root example1HalfTree.graph 0

private theorem example1_not_isRootedLeaf_one : ¬ IsRootedLeaf example1HalfTree.graph 0 1 := by
  rw [isRootedLeaf_iff_degree_eq_one]; decide

private theorem example1_not_isRootedLeaf_two : ¬ IsRootedLeaf example1HalfTree.graph 0 2 := by
  rw [isRootedLeaf_iff_degree_eq_one]; decide

private theorem example1_val_lt_three_of_not_isRootedLeaf {v : Fin 7}
    (hv : ¬ IsRootedLeaf example1HalfTree.graph 0 v) : v.val < 3 := by
  rw [isRootedLeaf_iff_degree_eq_one] at hv
  revert v hv; decide

private def fig2ToGlued : Fin 10 → GluedTreeVertex example1HalfTree.graph 0
  | 0 => .inl ⟨0, example1_not_isRootedLeaf_zero⟩
  | 1 => .inl ⟨1, example1_not_isRootedLeaf_one⟩
  | 2 => .inl ⟨2, example1_not_isRootedLeaf_two⟩
  | 3 => .inr 3
  | 4 => .inr 4
  | 5 => .inr 5
  | 6 => .inr 6
  | 7 => .inr 0
  | 8 => .inr 1
  | 9 => .inr 2

private def fig2FromGlued : GluedTreeVertex example1HalfTree.graph 0 → Fin 10
  | .inl u => ⟨u.1.val, by have := example1_val_lt_three_of_not_isRootedLeaf u.2; omega⟩
  | .inr 0 => 7
  | .inr 1 => 8
  | .inr 2 => 9
  | .inr 3 => 3
  | .inr 4 => 4
  | .inr 5 => 5
  | .inr 6 => 6

private def fig2Proj : Fin 10 → Fin 7
  | 0 | 7 => 0
  | 1 | 8 => 1
  | 2 | 9 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6

private theorem gluedProj_fig2ToGlued (u : Fin 10) :
    gluedProj (fig2ToGlued u) = fig2Proj u := by
  fin_cases u <;> simp [fig2ToGlued, fig2Proj]

private theorem inLeftTree_fig2ToGlued (u : Fin 10) :
    InLeftTree (fig2ToGlued u) (fig2Proj u) ↔ u.val ≤ 6 := by
  fin_cases u <;>
    simp only [fig2ToGlued, fig2Proj, inLeftTree_inl, inLeftTree_inr,
      isRootedLeaf_iff_degree_eq_one] <;> decide

private theorem inRightTree_fig2ToGlued (u : Fin 10) :
    InRightTree (fig2ToGlued u) (fig2Proj u) ↔ 3 ≤ u.val := by
  fin_cases u <;> simp [fig2ToGlued, fig2Proj]

/-- Explicit graph isomorphism identifying `fig2GluedGraph` (`fig:glued_tree_leaf_identification`)
with `gluedSignedTree example1HalfTree 0`. -/
def fig2GluedIso : fig2GluedGraph.graph ≃g (gluedSignedTree example1HalfTree 0).graph where
  toFun := fig2ToGlued
  invFun := fig2FromGlued
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by
    rcases y with ⟨v, hv⟩ | w
    · have hlt := example1_val_lt_three_of_not_isRootedLeaf hv
      fin_cases v <;> simp_all [fig2ToGlued, fig2FromGlued]
    · fin_cases w <;> rfl
  map_rel_iff' {x y} := by
    rw [gluedSignedTree_graph]
    change (gluedTree example1HalfTree.graph 0).Adj (fig2ToGlued x) (fig2ToGlued y) ↔
      fig2GluedGraph.graph.Adj x y
    rw [gluedTree_adj_iff_gluedProj, gluedProj_fig2ToGlued x, gluedProj_fig2ToGlued y,
      inLeftTree_fig2ToGlued x, inLeftTree_fig2ToGlued y,
      inRightTree_fig2ToGlued x, inRightTree_fig2ToGlued y,
      example1HalfTree_adj_iff, fig2GluedGraph_adj_iff]
    revert x y; decide

@[simp]
theorem fig2GluedIso_zero : fig2GluedIso 0 = gluedLeftRoot example1HalfTree.graph 0 := by
  rw [gluedLeftRoot_def]; rfl

@[simp]
theorem fig2GluedIso_seven : fig2GluedIso 7 = gluedRightRoot example1HalfTree.graph 0 := by
  rw [gluedRightRoot_def]; rfl

/-- `fig2GluedIso` preserves all edge signs between `fig2GluedGraph` and
`gluedSignedTree example1HalfTree 0`. -/
theorem fig2GluedIso_sign (u v : Fin 10) (h : fig2GluedGraph.graph.Adj u v) :
    (gluedSignedTree example1HalfTree 0).sign s(fig2GluedIso u, fig2GluedIso v) =
      fig2GluedGraph.sign s(u, v) := by
  rw [gluedSignedTree_sign]
  change example1HalfTree.sign s(gluedProj (fig2ToGlued u), gluedProj (fig2ToGlued v)) =
    fig2GluedGraph.sign s(u, v)
  rw [gluedProj_fig2ToGlued u, gluedProj_fig2ToGlued v, example1HalfTree_sign,
    fig2GluedGraph_sign]
  revert u v h; decide

/-- The graph distance between roots `0` and `7` in `fig2GluedGraph` is `4`. -/
theorem fig2GluedGraph_dist_roots : fig2GluedGraph.graph.dist 0 7 = 4 := by
  rw [← iso_dist_eq fig2GluedIso 0 7, fig2GluedIso_zero, fig2GluedIso_seven,
    gluedSignedTree_graph]
  exact gluedTree_dist_roots example1HalfTree_isAlternatingUniformSignedTree

/-- At `α = 1 / 2`, `fig2GluedGraph` exhibits Perfect State Transfer between `0` and `7` at all
times `t = 8 * k + 4` (`4, 12, 20, ...`). -/
theorem fig2GluedGraph_hasPST_periodic (k : ℕ) :
    fig2GluedGraph.HasPST (1 / 2) 0 7 (8 * k + 4) := by
  rw [← hasPST_map_iso_iff fig2GluedIso fig2GluedIso_sign (1 / 2) 0 7 (8 * k + 4),
    fig2GluedIso_zero, fig2GluedIso_seven, show 8 * k + 4 = (4 * k + 2) * 2 by ring]
  exact gluedSignedTree_hasPST_roots_periodic example1HalfTree_isAlternatingUniformSignedTree k

end Example1

/-! ### Eight-Mode Subspace: Observation 2 Exact Periodicity and Observation 1 Analysis -/

section EightModeAnalysis

private def pairLayer (u v : Fin 10) : Fin 8 :=
  if u = 0 then 0
  else if u = 1 ∨ u = 2 then
    if v = 0 then 1 else 2
  else if u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 then
    if v = 1 ∨ v = 2 then 3 else 4
  else if u = 8 ∨ u = 9 then
    if v = 7 then 6 else 5
  else 7

private def dartLayer (e : fig2GluedGraph.graph.Dart) : Fin 8 :=
  pairLayer e.fst e.snd

private def shiftPerm : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private theorem shiftPerm_invol (i : Fin 8) : shiftPerm (shiftPerm i) = i := by
  fin_cases i <;> rfl

private theorem dartLayer_symm (e : fig2GluedGraph.graph.Dart) :
    dartLayer e.symm = shiftPerm (dartLayer e) := by
  rcases e with ⟨⟨u, v⟩, h⟩; change pairLayer v u = shiftPerm (pairLayer u v)
  rw [fig2GluedGraph_adj_iff] at h; revert u v h; decide

private def layerCard : Fin 8 → ℕ | 0 | 1 | 6 | 7 => 2 | 2 | 3 | 4 | 5 => 4

private def layerWeight : Fin 8 → ℝ | 0 | 1 | 6 | 7 => (Real.sqrt 2)⁻¹ | 2 | 3 | 4 | 5 => 1 / 2

private theorem layerWeight_shiftPerm (i : Fin 8) :
    layerWeight (shiftPerm i) = layerWeight i := by fin_cases i <;> rfl

private def modeVec (i : Fin 8) (e : fig2GluedGraph.graph.Dart) : ℂ :=
  if dartLayer e = i then (layerWeight i : ℂ) else 0

private theorem fig2_degree_zero : fig2GluedGraph.graph.degree 0 = 2 := by decide

private theorem fig2_degree_seven : fig2GluedGraph.graph.degree 7 = 2 := by decide

private theorem modeVec_zero : modeVec 0 = fig2GluedGraph.vertexState 0 := by
  ext e; rw [SignedSimpleGraph.vertexState_apply, fig2GluedGraph.card_outgoingDarts,
    fig2_degree_zero]
  rcases e with ⟨⟨u, v⟩, h⟩
  have hl : (pairLayer u v = 0) ↔ (u = 0) := by
    rw [fig2GluedGraph_adj_iff] at h; revert u v h; decide
  dsimp only [modeVec, dartLayer, layerWeight]; simp [hl]

private theorem modeVec_seven : modeVec 7 = fig2GluedGraph.vertexState 7 := by
  ext e; rw [SignedSimpleGraph.vertexState_apply, fig2GluedGraph.card_outgoingDarts,
    fig2_degree_seven]
  rcases e with ⟨⟨u, v⟩, h⟩
  have hl : (pairLayer u v = 7) ↔ (u = 7) := by
    rw [fig2GluedGraph_adj_iff] at h; revert u v h; decide
  dsimp only [modeVec, dartLayer, layerWeight]; simp [hl]

private theorem card_dartLayer_eq (i : Fin 8) :
    (Finset.univ.filter fun e : fig2GluedGraph.graph.Dart ↦ dartLayer e = i).card =
      layerCard i := by
  have hbij :
      (Finset.univ.filter fun e : fig2GluedGraph.graph.Dart ↦ dartLayer e = i).card =
        (Finset.univ.filter fun p : Fin 10 × Fin 10 ↦
          fig2GluedGraph.graph.Adj p.1 p.2 ∧ pairLayer p.1 p.2 = i).card :=
    Finset.card_bij (fun e _ ↦ (e.fst, e.snd))
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e.adj, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ by ext : 1; exact h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩, rfl⟩)
  rw [hbij]
  simp only [fig2GluedGraph_adj_iff]
  revert i; decide

private theorem dotProduct_star_modeVec (i j : Fin 8) :
    star (modeVec i) ⬝ᵥ modeVec j = if i = j then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, modeVec]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : ∀ e : fig2GluedGraph.graph.Dart,
        star (if dartLayer e = i then (layerWeight i : ℂ) else 0) *
          (if dartLayer e = i then (layerWeight i : ℂ) else 0) =
        if dartLayer e = i then ((layerWeight i ^ 2 : ℝ) : ℂ) else 0 := fun e ↦ by
      split_ifs
      · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      · simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_dartLayer_eq]
    have hw : (layerCard i : ℝ) * layerWeight i ^ 2 = 1 := by
      fin_cases i <;> simp [layerCard, layerWeight] <;> norm_num
    exact_mod_cast hw
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hij (h1.symm.trans h2))
    · simp
    · simp
    · simp

private theorem fig2_shiftMatrix_mulVec_modeVec (i : Fin 8) :
    fig2GluedGraph.shiftMatrix.mulVec (modeVec i) = modeVec (shiftPerm i) := by
  ext f
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single f.symm
    (fun e _ hef ↦ by
      have hne : f ≠ e.symm := fun h ↦ hef (by rw [h, Dart.symm_symm])
      simp [SignedSimpleGraph.shiftMatrix_apply, hne])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  have hself : fig2GluedGraph.shiftMatrix f f.symm = 1 := by
    simp [SignedSimpleGraph.shiftMatrix_apply]
  rw [hself, one_mul]
  simp only [modeVec, dartLayer_symm, ← layerWeight_shiftPerm i]
  have hiff : (shiftPerm (dartLayer f) = i) ↔ (dartLayer f = shiftPerm i) :=
    ⟨fun h ↦ by rw [← h, shiftPerm_invol], fun h ↦ by rw [h, shiftPerm_invol]⟩
  simp [hiff]

private def fig2PosOutDeg : Fin 10 → ℕ
  | 0 | 7 => 2
  | 1 | 2 | 8 | 9 => 1
  | 3 | 4 | 5 | 6 => 0

private def fig2NegOutDeg : Fin 10 → ℕ
  | 0 | 7 => 0
  | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 => 2

private theorem fig2_posOutDeg (u : Fin 10) :
    fig2GluedGraph.posOutDeg u = fig2PosOutDeg u := by
  rw [fig2GluedGraph.posOutDeg_eq_card_filter]
  simp only [fig2GluedGraph_adj_iff, fig2GluedGraph_sign]
  revert u; decide

private theorem fig2_negOutDeg (u : Fin 10) :
    fig2GluedGraph.negOutDeg u = fig2NegOutDeg u := by
  rw [fig2GluedGraph.negOutDeg_eq_card_filter]
  simp only [fig2GluedGraph_adj_iff, fig2GluedGraph_sign]
  revert u; decide

private def layerProb (α : ℝ) : Fin 8 → ℝ
  | 0 | 3 | 4 | 7 => 1 / 2
  | 1 | 6 => α
  | 2 | 5 => (1 - α) / 2

private theorem fig2_arcProb (α : ℝ) (e : fig2GluedGraph.graph.Dart) :
    fig2GluedGraph.arcProb α e = layerProb α (dartLayer e) := by
  rcases e with ⟨⟨u, v⟩, h⟩
  rw [SignedSimpleGraph.arcProb_def, SignedSimpleGraph.dartSign_mk, fig2_posOutDeg,
    fig2_negOutDeg]
  change (if fig2NegOutDeg u = 0 then (fig2PosOutDeg u : ℝ)⁻¹
    else if fig2PosOutDeg u = 0 then (fig2NegOutDeg u : ℝ)⁻¹
    else match fig2GluedGraph.sign s(u, v) with
      | .pos => α / (fig2PosOutDeg u : ℝ)
      | .neg => (1 - α) / (fig2NegOutDeg u : ℝ)) = layerProb α (pairLayer u v)
  rw [fig2GluedGraph_adj_iff] at h
  fin_cases u <;> fin_cases v <;> simp_all [fig2PosOutDeg, fig2NegOutDeg, pairLayer, layerProb]

private def outLayerCount : Fin 8 → Fin 8 → ℕ
  | 0, 0 => 2
  | 1, 1 | 2, 1 => 1
  | 1, 2 | 2, 2 => 2
  | 3, 3 | 4, 3 | 3, 4 | 4, 4 => 1
  | 5, 5 | 6, 5 => 2
  | 5, 6 | 6, 6 => 1
  | 7, 7 => 2
  | _, _ => 0

private theorem card_outLayer_eq (f : fig2GluedGraph.graph.Dart) (i : Fin 8) :
    (Finset.univ.filter fun e : fig2GluedGraph.graph.Dart ↦
      e.fst = f.fst ∧ dartLayer e = i).card = outLayerCount (dartLayer f) i := by
  rcases f with ⟨⟨u, w⟩, h⟩
  have hbij :
      (Finset.univ.filter fun e : fig2GluedGraph.graph.Dart ↦
        e.fst = u ∧ dartLayer e = i).card =
      (Finset.univ.filter fun v : Fin 10 ↦
        fig2GluedGraph.graph.Adj u v ∧ pairLayer u v = i).card :=
    Finset.card_bij (fun e _ ↦ e.snd)
      (fun e he ↦ by
        obtain ⟨he1, he2⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1 ▸ e.adj, he1 ▸ he2⟩)
      (fun e₁ he₁ e₂ he₂ hs ↦ by
        ext : 1
        exact Prod.ext ((Finset.mem_filter.mp he₁).2.1.trans
          (Finset.mem_filter.mp he₂).2.1.symm) hs)
      (fun v hv ↦ ⟨⟨(u, v), (Finset.mem_filter.mp hv).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hv).2.2⟩, rfl⟩)
  change (Finset.univ.filter fun e : fig2GluedGraph.graph.Dart ↦
    e.fst = u ∧ dartLayer e = i).card = outLayerCount (pairLayer u w) i
  rw [hbij]
  simp only [fig2GluedGraph_adj_iff] at h ⊢
  revert u w i h; decide

private theorem fig2_coinMatrix_mulVec_modeVec (α : ℝ) (i : Fin 8)
    (f : fig2GluedGraph.graph.Dart) :
    (fig2GluedGraph.coinMatrix α).mulVec (modeVec i) f =
      ((2 * Real.sqrt (layerProb α (dartLayer f)) * Real.sqrt (layerProb α i) *
        layerWeight i * (outLayerCount (dartLayer f) i : ℝ) : ℝ) : ℂ) - modeVec i f := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ e : fig2GluedGraph.graph.Dart,
      fig2GluedGraph.coinMatrix α f e * modeVec i e =
        (if e.fst = f.fst ∧ dartLayer e = i then
          ((2 * Real.sqrt (layerProb α (dartLayer f)) * Real.sqrt (layerProb α i) *
            layerWeight i : ℝ) : ℂ)
        else 0) - if f = e then modeVec i f else 0 := fun e ↦ by
    rw [fig2GluedGraph.coinMatrix_apply_eq, fig2_arcProb α f, fig2_arcProb α e]
    by_cases hfe : e.fst = f.fst
    · rw [hfe]
      by_cases hfl : dartLayer e = i
      · by_cases heq : f = e
        · subst heq; simp only [↓reduceIte, hfl, and_self, modeVec]; push_cast; ring
        · simp only [↓reduceIte, hfl, heq, and_self, modeVec]; push_cast; ring
      · by_cases heq : f = e
        · subst heq; simp [hfl, modeVec]
        · simp [hfl, heq, modeVec]
    · have hfe' : ¬ (f.fst = e.fst) := fun h ↦ hfe h.symm
      have hne : ¬ (f = e) := fun h ↦ hfe' (congrArg (fun d ↦ d.fst) h)
      simp only [hfe, hfe', hne, false_and, ↓reduceIte, zero_mul, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ e : fig2GluedGraph.graph.Dart,
      if e.fst = f.fst ∧ dartLayer e = i then
        ((2 * Real.sqrt (layerProb α (dartLayer f)) * Real.sqrt (layerProb α i) *
          layerWeight i : ℝ) : ℂ)
      else 0) =
      ((outLayerCount (dartLayer f) i : ℂ) *
        ((2 * Real.sqrt (layerProb α (dartLayer f)) * Real.sqrt (layerProb α i) *
          layerWeight i : ℝ) : ℂ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_outLayer_eq]
  have hs2 : (∑ e : fig2GluedGraph.graph.Dart, if f = e then modeVec i f else 0) =
      modeVec i f := by simp
  rw [hs1, hs2]
  push_cast; ring

private def modeCombo (a : Fin 8 → ℂ) : fig2GluedGraph.graph.Dart → ℂ :=
  ∑ i : Fin 8, a i • modeVec i

private def initCoeffs (i : Fin 8) : ℂ := if i = 0 then 1 else 0

private def targetCoeffs (i : Fin 8) : ℂ := if i = 7 then 1 else 0

private theorem modeVec_zero_eq_modeCombo : modeVec 0 = modeCombo initCoeffs := by
  ext e
  simp [modeCombo, initCoeffs, Fin.sum_univ_eight]

private theorem modeVec_seven_eq_modeCombo : modeVec 7 = modeCombo targetCoeffs := by
  ext e
  simp [modeCombo, targetCoeffs, Fin.sum_univ_eight]

private theorem dotProduct_star_modeVec_seven_modeCombo (a : Fin 8 → ℂ) :
    star (modeVec 7) ⬝ᵥ modeCombo a = a 7 := by
  simp only [modeCombo, Fin.sum_univ_eight, dotProduct_add, dotProduct_smul,
    dotProduct_star_modeVec, smul_eq_mul]
  norm_num

private def stepCoeffs (c s : ℂ) (a : Fin 8 → ℂ) (i : Fin 8) : ℂ :=
  if i = 0 then c * a 1 + s * a 2
  else if i = 1 then a 0
  else if i = 2 then a 4
  else if i = 3 then s * a 1 - c * a 2
  else if i = 4 then s * a 6 - c * a 5
  else if i = 5 then a 3
  else if i = 6 then a 7
  else c * a 6 + s * a 5

private theorem coin_sqrt_cross {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    2 * Real.sqrt α * Real.sqrt ((1 - α) / 2) * (1 / 2) * 2 =
      2 * Real.sqrt (α * (1 - α)) * (Real.sqrt 2)⁻¹ ∧
    2 * Real.sqrt ((1 - α) / 2) * Real.sqrt α * (Real.sqrt 2)⁻¹ * 1 =
      2 * Real.sqrt (α * (1 - α)) * (1 / 2) := by
  have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hdiv : Real.sqrt ((1 - α) / 2) = Real.sqrt (1 - α) * (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div h1m, div_eq_mul_inv]
  have hmul : Real.sqrt α * Real.sqrt (1 - α) = Real.sqrt (α * (1 - α)) :=
    (Real.sqrt_mul hα0 (1 - α)).symm
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  refine ⟨?_, ?_⟩
  · rw [hdiv]
    calc 2 * Real.sqrt α * (Real.sqrt (1 - α) * (Real.sqrt 2)⁻¹) * (1 / 2) * 2
        = 2 * (Real.sqrt α * Real.sqrt (1 - α)) * (Real.sqrt 2)⁻¹ := by ring
      _ = 2 * Real.sqrt (α * (1 - α)) * (Real.sqrt 2)⁻¹ := by rw [hmul]
  · rw [hdiv]
    calc 2 * (Real.sqrt (1 - α) * (Real.sqrt 2)⁻¹) * Real.sqrt α * (Real.sqrt 2)⁻¹ * 1
        = 2 * (Real.sqrt α * Real.sqrt (1 - α)) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
      _ = 2 * Real.sqrt (α * (1 - α)) * (1 / 2) := by rw [hmul, hsq2]

private theorem modeVec_eq_ofReal (i : Fin 8) (f : fig2GluedGraph.graph.Dart) :
    modeVec i f = ((if dartLayer f = i then layerWeight i else 0 : ℝ) : ℂ) := by
  dsimp only [modeVec]; split_ifs <;> simp

private theorem fig2_coinMatrix_modeVec_all {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let cr : ℝ := 2 * α - 1
    let sr : ℝ := 2 * Real.sqrt (α * (1 - α))
    (fig2GluedGraph.coinMatrix α).mulVec (modeVec 0) = modeVec 0 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 1) =
        (cr : ℂ) • modeVec 1 + (sr : ℂ) • modeVec 2 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 2) =
        (sr : ℂ) • modeVec 1 - (cr : ℂ) • modeVec 2 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 3) = modeVec 4 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 4) = modeVec 3 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 5) =
        (sr : ℂ) • modeVec 6 - (cr : ℂ) • modeVec 5 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 6) =
        (cr : ℂ) • modeVec 6 + (sr : ℂ) • modeVec 5 ∧
      (fig2GluedGraph.coinMatrix α).mulVec (modeVec 7) = modeVec 7 := by
  intro cr sr
  have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hhalf : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hα_sq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα0
  have h1m_sq : Real.sqrt ((1 - α) / 2) ^ 2 = (1 - α) / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hcross1, hcross2⟩ := coin_sqrt_cross hα0 hα1
  have h0 : 2 * Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ * 2 -
      (Real.sqrt 2)⁻¹ = (Real.sqrt 2)⁻¹ := by linear_combination 4 * (Real.sqrt 2)⁻¹ * hhalf
  have h11 : 2 * Real.sqrt α * Real.sqrt α * (Real.sqrt 2)⁻¹ * 1 - (Real.sqrt 2)⁻¹ =
      cr * (Real.sqrt 2)⁻¹ := by dsimp [cr]; linear_combination 2 * (Real.sqrt 2)⁻¹ * hα_sq
  have h12 : 2 * Real.sqrt ((1 - α) / 2) * Real.sqrt α * (Real.sqrt 2)⁻¹ * 1 - 0 =
      sr * (1 / 2) := by dsimp [sr]; linarith
  have h21 : 2 * Real.sqrt α * Real.sqrt ((1 - α) / 2) * (1 / 2) * 2 - 0 =
      sr * (Real.sqrt 2)⁻¹ := by dsimp [sr]; linarith
  have h22 : 2 * Real.sqrt ((1 - α) / 2) * Real.sqrt ((1 - α) / 2) * (1 / 2) * 2 - 1 / 2 =
      -(cr * (1 / 2)) := by dsimp [cr]; linear_combination 2 * h1m_sq
  have h33 : 2 * Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) * (1 / 2) * 1 - 1 / 2 = 0 := by
    linear_combination hhalf
  have h34 : 2 * Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) * (1 / 2) * 1 - 0 = 1 / 2 := by
    linear_combination hhalf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec, modeVec_eq_ofReal, ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_ofNat] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, modeVec_eq_ofReal]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modeVec_eq_ofReal]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_ofNat] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec, modeVec_eq_ofReal, modeVec_eq_ofReal,
      ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec, modeVec_eq_ofReal, modeVec_eq_ofReal,
      ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modeVec_eq_ofReal]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_ofNat] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, modeVec_eq_ofReal]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one] <;> (first | ring1 | linarith)
  · ext f; rw [fig2_coinMatrix_mulVec_modeVec, modeVec_eq_ofReal, ← Complex.ofReal_sub]
    congr 1; generalize dartLayer f = k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outLayerCount,
      layerProb, layerWeight, Fin.isValue, Fin.reduceEq, ↓reduceIte, Nat.cast_zero,
      Nat.cast_ofNat] <;> (first | ring1 | linarith)

private theorem fig2_szegedyWalk_mulVec_modeCombo {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {c s : ℂ} (hc : c = ((2 * α - 1 : ℝ) : ℂ))
    (hs : s = ((2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ)) (a : Fin 8 → ℂ) :
    (fig2GluedGraph.szegedyWalk α).mulVec (modeCombo a) = modeCombo (stepCoeffs c s a) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := fig2_coinMatrix_modeVec_all hα0 hα1
  rw [SignedSimpleGraph.szegedyWalk_def, ← Matrix.mulVec_mulVec]
  simp only [modeCombo, Fin.sum_univ_eight, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    fig2_shiftMatrix_mulVec_modeVec, shiftPerm]
  subst hc; subst hs; ext e
  simp only [stepCoeffs, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem fig2_szegedyWalk_pow_modeCombo {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {c s : ℂ} (hc : c = ((2 * α - 1 : ℝ) : ℂ))
    (hs : s = ((2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ)) (t : ℕ) (a : Fin 8 → ℂ) :
    ((fig2GluedGraph.szegedyWalk α) ^ t).mulVec (modeCombo a) =
      modeCombo ((stepCoeffs c s)^[t] a) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih,
      fig2_szegedyWalk_mulVec_modeCombo hα0 hα1 hc hs, Function.iterate_succ_apply']

private theorem half_c_and_s :
    (0 : ℂ) = ((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) ∧
      (1 : ℂ) = ((2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) : ℝ) : ℂ) := by
  refine ⟨by push_cast; norm_num, ?_⟩
  have hr : (1 : ℝ) = 2 * Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact_mod_cast hr

private theorem fig2_szegedyWalk_half_pow_eight :
    ((fig2GluedGraph.szegedyWalk (1 / 2)) ^ 8).mulVec (fig2GluedGraph.vertexState 0) =
      fig2GluedGraph.vertexState 0 := by
  obtain ⟨hc, hs⟩ := half_c_and_s
  rw [← modeVec_zero, modeVec_zero_eq_modeCombo,
    fig2_szegedyWalk_pow_modeCombo (by norm_num) (by norm_num) hc hs 8]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
      Function.iterate_zero_apply, stepCoeffs, initCoeffs, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] <;> norm_num

/-- On `fig2GluedGraph`, Perfect State Transfer from `0` to `7` at `α = 1 / 2` occurs at time `t`
if and only if `t % 8 = 4`. -/
theorem fig2GluedGraph_hasPST_iff (t : ℕ) :
    fig2GluedGraph.HasPST (1 / 2) 0 7 t ↔ t % 8 = 4 := by
  refine ⟨fun hpst ↦ ?_, fun hmod ↦ ?_⟩
  · have hdiv : t = t % 8 + 8 * (t / 8) := by have := Nat.div_add_mod t 8; omega
    have hpow_per : ∀ k : ℕ,
        ((fig2GluedGraph.szegedyWalk (1 / 2)) ^ (8 * k)).mulVec
          (fig2GluedGraph.vertexState 0) = fig2GluedGraph.vertexState 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [show 8 * (k + 1) = 8 * k + 8 by ring, pow_add, ← Matrix.mulVec_mulVec,
          fig2_szegedyWalk_half_pow_eight, ih]
    have hfid1 : fig2GluedGraph.stateFidelity (1 / 2) 0 7 (t % 8) = 1 := by
      have h1 := hpst.stateFidelity_eq_one
      rw [fig2GluedGraph.stateFidelity_def] at h1 ⊢
      rw [hdiv, pow_add, ← Matrix.mulVec_mulVec, hpow_per (t / 8)] at h1; exact h1
    obtain ⟨hc, hs⟩ := half_c_and_s
    set r := t % 8
    have hr_lt : r < 8 := Nat.mod_lt t (by omega)
    rw [fig2GluedGraph.stateFidelity_def, ← modeVec_zero, ← modeVec_seven,
      modeVec_zero_eq_modeCombo,
      fig2_szegedyWalk_pow_modeCombo (by norm_num) (by norm_num) hc hs r,
      dotProduct_star_modeVec_seven_modeCombo] at hfid1
    have hval : ((stepCoeffs 0 1)^[r] initCoeffs) 7 = if r = 4 then 1 else 0 := by
      interval_cases r <;>
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
          stepCoeffs, initCoeffs, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> norm_num
    rw [hval] at hfid1; by_contra hne; simp [hne] at hfid1
  · have hdiv : t = 8 * (t / 8) + 4 := by have := Nat.div_add_mod t 8; omega
    rw [hdiv]; exact fig2GluedGraph_hasPST_periodic (t / 8)

/-- For every coin bias `α ∈ [0, 1]`, the state-transfer fidelity from `0` to `7` on
`fig2GluedGraph` at ballistic arrival time `t = 4` is `16 * α ^ 2 * (1 - α) ^ 2`. -/
theorem fig2GluedGraph_stateFidelity_four {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fig2GluedGraph.stateFidelity α 0 7 4 = 16 * α ^ 2 * (1 - α) ^ 2 := by
  set c : ℂ := ((2 * α - 1 : ℝ) : ℂ)
  set s : ℂ := ((2 * Real.sqrt (α * (1 - α)) : ℝ) : ℂ)
  rw [fig2GluedGraph.stateFidelity_def, ← modeVec_zero, ← modeVec_seven,
    modeVec_zero_eq_modeCombo, fig2_szegedyWalk_pow_modeCombo hα0 hα1 rfl rfl 4,
    dotProduct_star_modeVec_seven_modeCombo]
  have hs_alg : ((stepCoeffs c s)^[4] initCoeffs) 7 = s * s := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      stepCoeffs, initCoeffs, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hs_eq : s * s = ((4 * α * (1 - α) : ℝ) : ℂ) := by
    dsimp only [s]
    have hsq : (2 * Real.sqrt (α * (1 - α))) * (2 * Real.sqrt (α * (1 - α))) =
        4 * α * (1 - α) := by
      calc (2 * Real.sqrt (α * (1 - α))) * (2 * Real.sqrt (α * (1 - α)))
          = 4 * (Real.sqrt (α * (1 - α)) * Real.sqrt (α * (1 - α))) := by ring
        _ = 4 * (α * (1 - α)) := by rw [Real.mul_self_sqrt (mul_nonneg hα0 (sub_nonneg.mpr hα1))]
        _ = 4 * α * (1 - α) := by ring
    exact_mod_cast hsq
  rw [hs_alg, hs_eq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]; ring

/-- For `α ∈ [0, 1]`, `fig2GluedGraph` achieves Perfect State Transfer at arrival time `t = 4` iff
`α = 1 / 2`. -/
theorem fig2GluedGraph_hasPST_four_iff {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fig2GluedGraph.HasPST α 0 7 4 ↔ α = 1 / 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := h.stateFidelity_eq_one
    rw [fig2GluedGraph_stateFidelity_four hα0 hα1] at h1
    have hfac : (2 * α - 1) ^ 2 * (2 - (2 * α - 1) ^ 2) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp hfac with hsq | hbig
    · linarith [sq_eq_zero_iff.mp hsq]
    · exfalso; nlinarith
  · rintro rfl; simpa using fig2GluedGraph_hasPST_periodic 0

/-- For every `α ∈ [93 / 200, 107 / 200]` (`|α - 1 / 2| ≤ 0.035`), the arrival-time fidelity at
`t = 4` on `fig2GluedGraph` exceeds `99 / 100`. -/
theorem fig2GluedGraph_stateFidelity_four_gt_99_of_mem_Icc {α : ℝ}
    (hα : α ∈ Set.Icc (93 / 200 : ℝ) (107 / 200)) :
    fig2GluedGraph.stateFidelity α 0 7 4 > 99 / 100 := by
  rcases hα with ⟨hlo, hhi⟩
  rw [fig2GluedGraph_stateFidelity_four (by linarith) (by linarith)]
  have hprod : 9951 / 10000 ≤ 4 * α * (1 - α) := by nlinarith
  nlinarith

private theorem quarter_c_and_s :
    (-1 / 2 : ℂ) = ((2 * (1 / 4 : ℝ) - 1 : ℝ) : ℂ) ∧
      ((Real.sqrt 3 : ℂ) / 2) = ((2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) : ℝ) : ℂ) := by
  refine ⟨by push_cast; norm_num, ?_⟩
  have hr : Real.sqrt 3 / 2 = 2 * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) := by
    rw [show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  simpa using congrArg Complex.ofReal hr

private theorem quarter_sqrt_sq : ((Real.sqrt 3 : ℂ) / 2) ^ 2 = 3 / 4 := by
  have hr : (Real.sqrt 3 / 2 : ℝ) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simpa using congrArg Complex.ofReal hr

private theorem quarter_alg_period_and_overlap {s : ℂ} (hs2 : s ^ 2 = 3 / 4) :
    (stepCoeffs (-1 / 2) s)^[12] initCoeffs = initCoeffs ∧
      ∀ r : ℕ, r < 12 →
        ((stepCoeffs (-1 / 2) s)^[r] initCoeffs) 7 =
          if r = 4 ∨ r = 8 then 3 / 4 else if r = 6 then -3 / 4 else 0 := by
  have hs3 : s ^ 3 = 3 / 4 * s := by linear_combination s * hs2
  let a4 : Fin 8 → ℂ := fun i ↦
    if i = 0 then 1 / 4 else if i = 3 then -s / 2 else if i = 4 then s / 2
    else if i = 7 then 3 / 4 else 0
  let a8 : Fin 8 → ℂ := fun i ↦
    if i = 0 then 1 / 4 else if i = 3 then s / 2 else if i = 4 then -s / 2
    else if i = 7 then 3 / 4 else 0
  have h4 : (stepCoeffs (-1 / 2) s)^[4] initCoeffs = a4 := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
        Function.iterate_zero_apply, stepCoeffs, initCoeffs, a4, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;>
      ring_nf
    simp only [hs2]
  have h8 : (stepCoeffs (-1 / 2) s)^[4] a4 = a8 := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
        Function.iterate_zero_apply, stepCoeffs, a4, a8, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;>
      ring_nf <;>
      (first | (simp only [hs2]; ring) | (simp only [hs3]; ring))
  have h12 : (stepCoeffs (-1 / 2) s)^[4] a8 = initCoeffs := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
        Function.iterate_zero_apply, stepCoeffs, a8, initCoeffs, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;>
      ring_nf <;>
      (first | (simp only [hs2]; ring) | (simp only [hs3]; ring))
  refine ⟨?_, fun r hr ↦ ?_⟩
  · change (stepCoeffs (-1 / 2) s)^[4 + (4 + 4)] initCoeffs = initCoeffs
    rw [Function.iterate_add_apply, Function.iterate_add_apply, h4, h8, h12]
  · interval_cases r <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
        stepCoeffs, initCoeffs, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring_nf <;> norm_num <;>
      (first | exact hs2 | linear_combination s ^ 2 * hs2)

/-- Exact period `12` of the source state `|0⟩` at bias `α = 1 / 4` on `fig2GluedGraph`:
`(U_{1/4})^{12} |0⟩ = |0⟩`. -/
theorem fig2GluedGraph_szegedyWalk_quarter_pow_twelve :
    ((fig2GluedGraph.szegedyWalk (1 / 4)) ^ 12).mulVec (fig2GluedGraph.vertexState 0) =
      fig2GluedGraph.vertexState 0 := by
  obtain ⟨hc, hs⟩ := quarter_c_and_s
  rw [← modeVec_zero, modeVec_zero_eq_modeCombo,
    fig2_szegedyWalk_pow_modeCombo (by norm_num) (by norm_num) hc hs 12,
    (quarter_alg_period_and_overlap quarter_sqrt_sq).1]

/-- At `α = 1 / 4 ∈ (0, 1)`, the state-transfer fidelity from `0` to `7` on `fig2GluedGraph` never
exceeds `9 / 16 = 0.5625` (`< 2 / 3 < 99 / 100`) for any discrete time `t : ℕ`. -/
theorem fig2GluedGraph_stateFidelity_quarter_le (t : ℕ) :
    fig2GluedGraph.stateFidelity (1 / 4) 0 7 t ≤ 9 / 16 := by
  have hper : ∀ k : ℕ,
      ((fig2GluedGraph.szegedyWalk (1 / 4)) ^ (12 * k)).mulVec
        (fig2GluedGraph.vertexState 0) = fig2GluedGraph.vertexState 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 12 * (k + 1) = 12 * k + 12 by ring, pow_add, ← Matrix.mulVec_mulVec,
        fig2GluedGraph_szegedyWalk_quarter_pow_twelve, ih]
  have hmod_eq :
      fig2GluedGraph.stateFidelity (1 / 4) 0 7 t =
        fig2GluedGraph.stateFidelity (1 / 4) 0 7 (t % 12) := by
    have hdiv : t = t % 12 + 12 * (t / 12) := by have := Nat.div_add_mod t 12; omega
    rw [fig2GluedGraph.stateFidelity_def, fig2GluedGraph.stateFidelity_def]
    conv_lhs => rw [hdiv, pow_add, ← Matrix.mulVec_mulVec, hper (t / 12)]
  rw [hmod_eq]
  obtain ⟨hc, hs⟩ := quarter_c_and_s
  set r := t % 12
  have hr_lt : r < 12 := Nat.mod_lt t (by omega)
  rw [fig2GluedGraph.stateFidelity_def, ← modeVec_zero, ← modeVec_seven,
    modeVec_zero_eq_modeCombo,
    fig2_szegedyWalk_pow_modeCombo (by norm_num) (by norm_num) hc hs r,
    dotProduct_star_modeVec_seven_modeCombo,
    (quarter_alg_period_and_overlap quarter_sqrt_sq).2 r hr_lt]
  split_ifs <;> norm_num

/-- At `α = 1 / 4`, `fig2GluedGraph` does not admit Perfect State Transfer between `0` and `7` at
any discrete time `t : ℕ`. -/
theorem fig2GluedGraph_not_admitsPST_quarter :
    ¬ fig2GluedGraph.AdmitsPST (1 / 4) 0 7 := by
  rw [SignedSimpleGraph.admitsPST_iff]
  rintro ⟨t, ht⟩
  linarith [ht.stateFidelity_eq_one, fig2GluedGraph_stateFidelity_quarter_le t]

/-- Higher-harmonic Perfect State Transfer: at `α = (2 + √2) / 4 ∈ (0, 1)` (`α ≠ 1 / 2`),
`fig2GluedGraph` achieves unit-fidelity Perfect State Transfer from `0` to `7` at `t = 8`. -/
theorem fig2GluedGraph_hasPST_eight_sqrt2 :
    fig2GluedGraph.HasPST ((2 + Real.sqrt 2) / 4) 0 7 8 := by
  set α₀ : ℝ := (2 + Real.sqrt 2) / 4
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt_lt : Real.sqrt 2 < 2 := by nlinarith
  have hα0 : 0 ≤ α₀ := by dsimp [α₀]; linarith
  have hα1 : α₀ ≤ 1 := by dsimp [α₀]; linarith
  let c : ℂ := (Real.sqrt 2 : ℂ) / 2
  have hc2 : c ^ 2 = 1 / 2 := by
    have hr : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, hsq2]; norm_num
    simpa [c] using congrArg Complex.ofReal hr
  have hc_eq : c = ((2 * α₀ - 1 : ℝ) : ℂ) := by dsimp [α₀, c]; push_cast; ring
  have hs_eq : c = ((2 * Real.sqrt (α₀ * (1 - α₀)) : ℝ) : ℂ) := by
    have hprod : α₀ * (1 - α₀) = (Real.sqrt 2 / 4) ^ 2 := by
      dsimp [α₀]; linear_combination -(1 / 8 : ℝ) * hsq2
    have hr : Real.sqrt 2 / 2 = 2 * Real.sqrt (α₀ * (1 - α₀)) := by
      rw [hprod, Real.sqrt_sq (by positivity)]; ring
    simpa [c] using congrArg Complex.ofReal hr
  let a4 : Fin 8 → ℂ := fun i ↦
    if i = 0 then 1 / 2 else if i = 3 then 1 / 2 else if i = 4 then -1 / 2
    else if i = 7 then 1 / 2 else 0
  have h4 : (stepCoeffs c c)^[4] initCoeffs = a4 := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
        Function.iterate_zero_apply, stepCoeffs, initCoeffs, a4, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;>
      ring_nf <;>
      simp only [hc2]
    ring
  have h8 : (stepCoeffs c c)^[4] a4 = targetCoeffs := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Function.iterate_succ_apply',
        Function.iterate_zero_apply, stepCoeffs, a4, targetCoeffs, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;>
      ring_nf
    simp only [hc2]
    ring
  rw [SignedSimpleGraph.hasPST_iff]
  refine ⟨by rw [fig2_degree_zero]; omega, by rw [fig2_degree_seven]; omega, 1, norm_one, ?_⟩
  rw [one_smul, ← modeVec_zero, ← modeVec_seven, modeVec_zero_eq_modeCombo,
    modeVec_seven_eq_modeCombo, fig2_szegedyWalk_pow_modeCombo hα0 hα1 hc_eq hs_eq 8]
  congr 1; change (stepCoeffs c c)^[4 + 4] initCoeffs = targetCoeffs
  rw [Function.iterate_add_apply, h4, h8]

end EightModeAnalysis

/-! ### Fifteen-Vertex Depth-Three Complete Binary Glued Tree -/

section DepthThreeBinaryTree

/-- Edge finset of the fifteen-vertex depth-`3` complete binary tree. -/
def fig3HalfEdgeFinset : Finset (Sym2 (Fin 15)) :=
  {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6),
   s(3, 7), s(3, 8), s(4, 9), s(4, 10), s(5, 11), s(5, 12), s(6, 13), s(6, 14)}

theorem fig3HalfEdgeFinset_def :
    fig3HalfEdgeFinset =
      {s(0, 1), s(0, 2), s(1, 3), s(1, 4), s(2, 5), s(2, 6),
       s(3, 7), s(3, 8), s(4, 9), s(4, 10), s(5, 11), s(5, 12), s(6, 13), s(6, 14)} := by rfl

/-- Fifteen-vertex depth-`3` complete binary signed tree rooted at `0`, with negative level-`2`
edges `{1, 3}`, `{1, 4}`, `{2, 5}`, `{2, 6}` and positive level-`1` and level-`3` edges. -/
def fig3HalfTreeA : SignedSimpleGraph (Fin 15) where
  graph := SimpleGraph.fromEdgeSet (fig3HalfEdgeFinset : Set (Sym2 (Fin 15)))
  sign e := if e ∈ ({s(1, 3), s(1, 4), s(2, 5), s(2, 6)} : Finset (Sym2 (Fin 15)))
    then .neg else .pos

theorem fig3HalfTreeA_def :
    fig3HalfTreeA =
      ⟨SimpleGraph.fromEdgeSet (fig3HalfEdgeFinset : Set (Sym2 (Fin 15))),
        fun e ↦ if e ∈ ({s(1, 3), s(1, 4), s(2, 5), s(2, 6)} : Finset (Sym2 (Fin 15)))
          then .neg else .pos⟩ := by rfl

@[simp]
theorem fig3HalfTreeA_adj_iff (u v : Fin 15) :
    fig3HalfTreeA.graph.Adj u v ↔ s(u, v) ∈ fig3HalfEdgeFinset ∧ u ≠ v := by
  simp [fig3HalfTreeA, SimpleGraph.fromEdgeSet_adj]

@[simp]
theorem fig3HalfTreeA_sign (e : Sym2 (Fin 15)) :
    fig3HalfTreeA.sign e =
      if e ∈ ({s(1, 3), s(1, 4), s(2, 5), s(2, 6)} : Finset (Sym2 (Fin 15)))
        then .neg else .pos := by rfl

/-- Decidable adjacency on `fig3HalfTreeA.graph`. -/
instance instDecidableRelFig3HalfTreeAAdj : DecidableRel fig3HalfTreeA.graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig3HalfTreeA_adj_iff u v).symm

private def fig3Parent (u : Fin 15) : Fin 15 := ⟨(u.val - 1) / 2, by omega⟩

private def fig3Depth (u : Fin 15) : ℕ :=
  if u = 0 then 0 else if u.val ≤ 2 then 1 else if u.val ≤ 6 then 2 else 3

private theorem fig3HalfTreeA_edgeFinset_card :
    fig3HalfTreeA.graph.edgeFinset.card = 14 := by
  have hedge : fig3HalfTreeA.graph.edgeFinset = fig3HalfEdgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, fig3HalfTreeA_adj_iff]
      revert u v; decide
  rw [hedge]; decide

/-- `fig3HalfTreeA` is a depth-`3` alternating uniform rooted signed tree rooted at `0`. -/
theorem fig3HalfTreeA_isAlternatingUniformSignedTree :
    IsAlternatingUniformSignedTree fig3HalfTreeA 0 3 alternatingLevelSign := by
  have hpar : ∀ u : Fin 15, u ≠ 0 →
      (fig3Parent u).val < u.val ∧ fig3HalfTreeA.graph.Adj (fig3Parent u) u ∧
        fig3Depth u = fig3Depth (fig3Parent u) + 1 := by
    intro u; simp only [fig3HalfTreeA_adj_iff]; revert u; decide
  have hT : fig3HalfTreeA.graph.IsTree := isTree_of_decreasing_parent fig3HalfTreeA.graph
    fig3Parent (fun u hu ↦ ⟨(hpar u hu).1, (hpar u hu).2.1⟩)
    (by rw [fig3HalfTreeA_edgeFinset_card])
  obtain ⟨hdist, hchild⟩ :=
    dist_and_isChild_of_decreasing_parent hT fig3Parent fig3Depth rfl hpar
  refine
    { isTree := hT
      depth_pos := by omega
      exists_rootedLeaf := ⟨7, isRootedLeaf_iff_degree_eq_one.mpr (by decide)⟩
      dist_eq_of_isRootedLeaf := fun v hv ↦ by
        rw [hdist v]
        have hv' := isRootedLeaf_iff_degree_eq_one.mp hv
        revert v hv'; decide
      sign_eq_levelSign := fun u v hcv ↦ by
        obtain ⟨hv, rfl⟩ := (hchild u v).mp hcv
        clear hcv
        rw [hdist v, fig3HalfTreeA_sign, alternatingLevelSign_def]
        revert v hv; decide
      levelSign_ne := fun k _ _ ↦ alternatingLevelSign_ne_succ k }

/-- The `22`-vertex glued complete binary tree of `fig3HalfTreeA` has graph distance `6` between
its two roots. -/
theorem fig3HalfTreeA_dist_roots :
    (gluedTree fig3HalfTreeA.graph 0).dist
      (gluedLeftRoot fig3HalfTreeA.graph 0) (gluedRightRoot fig3HalfTreeA.graph 0) = 6 :=
  gluedTree_dist_roots fig3HalfTreeA_isAlternatingUniformSignedTree

/-- `gluedSignedTree fig3HalfTreeA 0` exhibits Perfect State Transfer between its roots at
`α = 1 / 2` and all times `t = 12 * k + 6` (`6, 18, 30, ...`). -/
theorem fig3HalfTreeA_hasPST_periodic (k : ℕ) :
    (gluedSignedTree fig3HalfTreeA 0).HasPST (1 / 2)
      (gluedLeftRoot fig3HalfTreeA.graph 0) (gluedRightRoot fig3HalfTreeA.graph 0)
      (12 * k + 6) := by
  rw [show 12 * k + 6 = (4 * k + 2) * 3 by ring]
  exact gluedSignedTree_hasPST_roots_periodic fig3HalfTreeA_isAlternatingUniformSignedTree k

end DepthThreeBinaryTree

/-! ### Fault-Tolerant Subtree Pruning on Glued Signed Trees -/

section FaultTolerantPruning

/-- Scoped decidability of `IsTree.IsAncestor` on equality-decidable vertex types via
`ancestorFinset`. -/
scoped instance instDecidablePredIsAncestor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) (r v : V) : DecidablePred (hT.IsAncestor r v) :=
  fun x ↦ decidable_of_iff (v ∈ hT.ancestorFinset r x) hT.mem_ancestorFinset_iff

/-- Pruned half-tree obtained by removing the rooted sector (descendant subtree) below a damaged
child vertex `v` from `(S, r)`. -/
def prunedHalfTree {V : Type*} (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree) (v : V) :
    SignedSimpleGraph {x : V // ¬ hT.IsAncestor r v x} where
  graph := S.graph.induce {x : V | ¬ hT.IsAncestor r v x}
  sign e := S.sign (e.map Subtype.val)

theorem prunedHalfTree_def {V : Type*} (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree)
    (v : V) :
    prunedHalfTree S r hT v =
      ⟨S.graph.induce {x : V | ¬ hT.IsAncestor r v x}, fun e ↦ S.sign (e.map Subtype.val)⟩ := by
  rfl

@[simp]
theorem prunedHalfTree_graph {V : Type*} (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree)
    (v : V) :
    (prunedHalfTree S r hT v).graph = S.graph.induce {x : V | ¬ hT.IsAncestor r v x} := by rfl

@[simp]
theorem prunedHalfTree_sign {V : Type*} (S : SignedSimpleGraph V) (r : V) (hT : S.graph.IsTree)
    (v : V) (e : Sym2 {x : V // ¬ hT.IsAncestor r v x}) :
    (prunedHalfTree S r hT v).sign e = S.sign (e.map Subtype.val) := by rfl

/-- Decidable adjacency on `(prunedHalfTree S r hT v).graph`. -/
instance instDecidableRelPrunedHalfTreeAdj {V : Type*} (S : SignedSimpleGraph V)
    [DecidableRel S.graph.Adj] (r : V) (hT : S.graph.IsTree) (v : V) :
    DecidableRel (prunedHalfTree S r hT v).graph.Adj :=
  fun x y ↦ decidable_of_iff (S.graph.Adj x.1 y.1) (by rw [prunedHalfTree_graph]; rfl)

/-- Surviving root vertex `r` inside `prunedHalfTree S r hT v` for any non-root vertex `v ≠ r`. -/
def prunedRoot {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {r v : V} (hv : v ≠ r) :
    {x : V // ¬ hT.IsAncestor r v x} :=
  ⟨r, fun hvr ↦ hv (hT.isAncestor_root_iff.mp hvr)⟩

theorem prunedRoot_def {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {r v : V} (hv : v ≠ r) :
    prunedRoot hT hv = ⟨r, fun hvr ↦ hv (hT.isAncestor_root_iff.mp hvr)⟩ := by rfl

@[simp]
theorem prunedRoot_val {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {r v : V} (hv : v ≠ r) :
    (prunedRoot hT hv).1 = r := by rfl

private theorem exists_induced_walk_length_eq {V : Type*} {G : SimpleGraph V} {s : Set V}
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (p : G.Walk a b) (hp : ∀ y ∈ p.support, y ∈ s) :
    ∃ q : (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hadj tail ih =>
    have hy : y ∈ s := hp y (by simp [SimpleGraph.Walk.support_cons])
    obtain ⟨qt, hlen⟩ := ih hy hb
      (fun w hw ↦ hp w (by simp [SimpleGraph.Walk.support_cons, hw]))
    have hadj' : (G.induce s).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hadj
    exact ⟨SimpleGraph.Walk.cons hadj' qt, by simp [hlen]⟩

/-- Fault-tolerant subtree-pruning theorem: in any finite
`IsAlternatingUniformSignedTree S r d levelSign`, if a parent-child edge `(p, v)` is damaged and
`p` retains at least one surviving child `w ≠ v`, then pruning `v`'s descendant subtree preserves
`IsAlternatingUniformSignedTree` at the same leaf depth `d` and `levelSign`. -/
theorem prunedHalfTree_isAlternatingUniformSignedTree {V : Type*} [Finite V]
    {S : SignedSimpleGraph V} {r : V} {d : ℕ} {levelSign : ℕ → Graph.Sign}
    (h : IsAlternatingUniformSignedTree S r d levelSign) {p v w : V}
    (hc : h.isTree.IsChild r p v) (hw : h.isTree.IsChild r p w) (hwv : w ≠ v) :
    IsAlternatingUniformSignedTree (prunedHalfTree S r h.isTree v)
      (prunedRoot h.isTree hc.ne_root) d levelSign := by
  rw [prunedHalfTree_def, prunedRoot_def]
  let s : Set V := {x : V | ¬ h.isTree.IsAncestor r v x}
  let G₀ : SimpleGraph s := S.graph.induce s
  let r' : s := ⟨r, fun hvr ↦ hc.ne_root (h.isTree.isAncestor_root_iff.mp hvr)⟩
  have hwalk : ∀ x : s, ∃ q : G₀.Walk r' x, q.length = S.graph.dist r x.1 := fun x ↦ by
    obtain ⟨q, hq⟩ := exists_induced_walk_length_eq r'.2 x.2 (h.isTree.uniquePath r x.1)
      (fun y hy hvy ↦ x.2 (h.isTree.isAncestor_trans hvy hy))
    exact ⟨q, hq.trans (h.isTree.uniquePath_length_eq_dist r x.1)⟩
  have hconn : G₀.Connected :=
    { preconnected := fun x y ↦
        let ⟨qx, _⟩ := hwalk x
        let ⟨qy, _⟩ := hwalk y
        qx.reachable.symm.trans qy.reachable
      nonempty := ⟨r'⟩ }
  have hT₀ : G₀.IsTree := ⟨hconn, h.isTree.isAcyclic.induce s⟩
  have hdist_eq : ∀ x : s, G₀.dist r' x = S.graph.dist r x.1 := fun x ↦ by
    obtain ⟨q, hq⟩ := hwalk x
    have hle1 : G₀.dist r' x ≤ S.graph.dist r x.1 := (SimpleGraph.dist_le q).trans_eq hq
    obtain ⟨q', hq'⟩ := (hT₀.connected r' x).exists_walk_length_eq_dist
    have hle2 : S.graph.dist r x.1 ≤ G₀.dist r' x :=
      (SimpleGraph.dist_le (q'.map (Embedding.induce s).toHom)).trans_eq
        (by rw [Walk.length_map, hq'])
    exact le_antisymm hle1 hle2
  have hchild_iff : ∀ x y : s, hT₀.IsChild r' x y ↔ h.isTree.IsChild r x.1 y.1 := fun x y ↦ by
    rw [hT₀.isChild_iff_adj_and_dist_eq, h.isTree.isChild_iff_adj_and_dist_eq, hdist_eq, hdist_eq]
    rfl
  have hnw_s : w ∈ s := fun hvw ↦
    Set.disjoint_left.mp (h.isTree.disjoint_sector_of_isChild_ne hc hw hwv.symm)
      hvw (h.isTree.self_mem_sector r w)
  have hleaf_iff : ∀ x : s, IsRootedLeaf G₀ r' x ↔ IsRootedLeaf S.graph r x.1 := fun x ↦ by
    rw [isRootedLeaf_iff_children_eq_empty hT₀, isRootedLeaf_iff_children_eq_empty h.isTree]
    refine and_congr (by simp [Subtype.ext_iff, r']) ⟨fun hemp ↦ ?_, fun hemp ↦ ?_⟩
    · ext c
      simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
      intro hxc
      by_cases hvc : c ∈ s
      · exact Set.eq_empty_iff_forall_notMem.mp hemp ⟨c, hvc⟩ ((hchild_iff x ⟨c, hvc⟩).mpr hxc)
      · have hanc : h.isTree.IsAncestor r v c := by simpa [s] using hvc
        rw [h.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hxc.ne_root,
          h.isTree.isAncestor_treeParent_of_isChild hxc] at hanc
        rcases hanc with rfl | hvx
        · have hxp : x.1 = p := hxc.unique_parent hc
          have hwx : h.isTree.IsChild r x.1 w := hxp ▸ hw
          exact Set.eq_empty_iff_forall_notMem.mp hemp ⟨w, hnw_s⟩
            ((hchild_iff x ⟨w, hnw_s⟩).mpr hwx)
        · exact x.2 hvx
    · ext y
      simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hxy ↦ Set.eq_empty_iff_forall_notMem.mp hemp y.1 ((hchild_iff x y).mp hxy)
  obtain ⟨l, hwl, hl⟩ := h.exists_rootedLeaf_in_sector w
  have hnl_s : l ∈ s := fun hvl ↦
    Set.disjoint_left.mp (h.isTree.disjoint_sector_of_isChild_ne hc hw hwv.symm) hvl hwl
  refine
    { isTree := hT₀
      depth_pos := h.depth_pos
      exists_rootedLeaf := ⟨⟨l, hnl_s⟩, (hleaf_iff ⟨l, hnl_s⟩).mpr hl⟩
      dist_eq_of_isRootedLeaf := fun x hx ↦
        (hdist_eq x).trans (h.dist_eq_of_isRootedLeaf x.1 ((hleaf_iff x).mp hx))
      sign_eq_levelSign := fun x y hxy ↦ by
        change S.sign s(x.1, y.1) = levelSign (G₀.dist r' y)
        rw [hdist_eq y]
        exact h.sign_eq_levelSign x.1 y.1 ((hchild_iff x y).mp hxy)
      levelSign_ne := h.levelSign_ne }

/-- Pruning a damaged branch with a surviving sibling preserves the root-to-root distance `2 * d`
of the glued tree. -/
theorem prunedHalfTree_dist_roots {V : Type*} [Finite V] {S : SignedSimpleGraph V} {r : V}
    {d : ℕ} {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    {p v w : V} (hc : h.isTree.IsChild r p v) (hw : h.isTree.IsChild r p w) (hwv : w ≠ v) :
    (gluedTree (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root)).dist
      (gluedLeftRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root))
      (gluedRightRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root)) =
      2 * d :=
  gluedTree_dist_roots (prunedHalfTree_isAlternatingUniformSignedTree h hc hw hwv)

/-- The pruned glued signed tree achieves Perfect State Transfer between its roots at `α = 1 / 2`
and arrival time `t = 2 * d`. -/
theorem prunedHalfTree_hasPST_roots {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj] {r : V} {d : ℕ}
    {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    {p v w : V} (hc : h.isTree.IsChild r p v) (hw : h.isTree.IsChild r p w) (hwv : w ≠ v) :
    (gluedSignedTree (prunedHalfTree S r h.isTree v) (prunedRoot h.isTree hc.ne_root)).HasPST
      (1 / 2)
      (gluedLeftRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root))
      (gluedRightRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root))
      (2 * d) :=
  gluedSignedTree_hasPST_roots (prunedHalfTree_isAlternatingUniformSignedTree h hc hw hwv)

/-- The pruned glued signed tree achieves Perfect State Transfer between its roots at `α = 1 / 2`
and all times `(4 * k + 2) * d`. -/
theorem prunedHalfTree_hasPST_roots_periodic {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedSimpleGraph V} [DecidableRel S.graph.Adj] {r : V} {d : ℕ}
    {levelSign : ℕ → Graph.Sign} (h : IsAlternatingUniformSignedTree S r d levelSign)
    {p v w : V} (hc : h.isTree.IsChild r p v) (hw : h.isTree.IsChild r p w) (hwv : w ≠ v)
    (k : ℕ) :
    (gluedSignedTree (prunedHalfTree S r h.isTree v) (prunedRoot h.isTree hc.ne_root)).HasPST
      (1 / 2)
      (gluedLeftRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root))
      (gluedRightRoot (prunedHalfTree S r h.isTree v).graph (prunedRoot h.isTree hc.ne_root))
      ((4 * k + 2) * d) :=
  gluedSignedTree_hasPST_roots_periodic
    (prunedHalfTree_isAlternatingUniformSignedTree h hc hw hwv) k

private theorem fig3_dist_eq (u : Fin 15) :
    fig3HalfTreeA.graph.dist 0 u = fig3Depth u := by
  have hpar : ∀ x : Fin 15, x ≠ 0 →
      (fig3Parent x).val < x.val ∧ fig3HalfTreeA.graph.Adj (fig3Parent x) x ∧
        fig3Depth x = fig3Depth (fig3Parent x) + 1 := by
    intro x; simp only [fig3HalfTreeA_adj_iff]; revert x; decide
  exact (dist_and_isChild_of_decreasing_parent
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree fig3Parent fig3Depth rfl hpar).1 u

private theorem fig3_isChild_four_nine :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 4 9 := by
  rw [fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.isChild_iff_adj_and_dist_eq,
    fig3_dist_eq 9, fig3_dist_eq 4]
  decide

private theorem fig3_isChild_four_ten :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 4 10 := by
  rw [fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.isChild_iff_adj_and_dist_eq,
    fig3_dist_eq 10, fig3_dist_eq 4]
  decide

private theorem fig3_isChild_two_five :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 2 5 := by
  rw [fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.isChild_iff_adj_and_dist_eq,
    fig3_dist_eq 5, fig3_dist_eq 2]
  decide

private theorem fig3_isChild_two_six :
    fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsChild 0 2 6 := by
  rw [fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.isChild_iff_adj_and_dist_eq,
    fig3_dist_eq 6, fig3_dist_eq 2]
  decide

/-- Pruned half-tree obtained when leaf edge `(4, 9)` of `fig3HalfTreeA` is damaged, removing
vertex `9`. -/
abbrev fig3TreeBHalfTree :
    SignedSimpleGraph {x : Fin 15 //
      ¬ fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsAncestor 0 9 x} :=
  prunedHalfTree fig3HalfTreeA 0 fig3HalfTreeA_isAlternatingUniformSignedTree.isTree 9

/-- Root of `fig3TreeBHalfTree`. -/
abbrev fig3TreeBRoot :
    {x : Fin 15 // ¬ fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsAncestor 0 9 x} :=
  prunedRoot fig3HalfTreeA_isAlternatingUniformSignedTree.isTree (by decide : (9 : Fin 15) ≠ 0)

/-- After damaging edge `(4, 9)` and pruning leaf `9` from `fig3HalfTreeA`, the resulting glued
tree still has root-to-root distance `6`. -/
theorem fig3TreeB_dist_roots :
    (gluedTree fig3TreeBHalfTree.graph fig3TreeBRoot).dist
      (gluedLeftRoot fig3TreeBHalfTree.graph fig3TreeBRoot)
      (gluedRightRoot fig3TreeBHalfTree.graph fig3TreeBRoot) = 6 :=
  prunedHalfTree_dist_roots fig3HalfTreeA_isAlternatingUniformSignedTree
    fig3_isChild_four_nine fig3_isChild_four_ten (by decide)

/-- After damaging edge `(4, 9)` and pruning leaf `9` from `fig3HalfTreeA`, the glued signed tree
achieves Perfect State Transfer at `α = 1 / 2` and all times `t = 12 * k + 6`. -/
theorem fig3TreeB_hasPST_periodic (k : ℕ) :
    (gluedSignedTree fig3TreeBHalfTree fig3TreeBRoot).HasPST (1 / 2)
      (gluedLeftRoot fig3TreeBHalfTree.graph fig3TreeBRoot)
      (gluedRightRoot fig3TreeBHalfTree.graph fig3TreeBRoot)
      (12 * k + 6) := by
  rw [show 12 * k + 6 = (4 * k + 2) * 3 by ring]
  exact prunedHalfTree_hasPST_roots_periodic fig3HalfTreeA_isAlternatingUniformSignedTree
    fig3_isChild_four_nine fig3_isChild_four_ten (by decide) k

/-- Pruned half-tree obtained when internal edge `(2, 5)` of `fig3HalfTreeA` is damaged, removing
the sector `{5, 11, 12}`. -/
abbrev fig3TreeCHalfTree :
    SignedSimpleGraph {x : Fin 15 //
      ¬ fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsAncestor 0 5 x} :=
  prunedHalfTree fig3HalfTreeA 0 fig3HalfTreeA_isAlternatingUniformSignedTree.isTree 5

/-- Root of `fig3TreeCHalfTree`. -/
abbrev fig3TreeCRoot :
    {x : Fin 15 // ¬ fig3HalfTreeA_isAlternatingUniformSignedTree.isTree.IsAncestor 0 5 x} :=
  prunedRoot fig3HalfTreeA_isAlternatingUniformSignedTree.isTree (by decide : (5 : Fin 15) ≠ 0)

/-- After damaging edge `(2, 5)` and pruning the subtree rooted at `5` from `fig3HalfTreeA`, the
resulting glued tree still has root-to-root distance `6`. -/
theorem fig3TreeC_dist_roots :
    (gluedTree fig3TreeCHalfTree.graph fig3TreeCRoot).dist
      (gluedLeftRoot fig3TreeCHalfTree.graph fig3TreeCRoot)
      (gluedRightRoot fig3TreeCHalfTree.graph fig3TreeCRoot) = 6 :=
  prunedHalfTree_dist_roots fig3HalfTreeA_isAlternatingUniformSignedTree
    fig3_isChild_two_five fig3_isChild_two_six (by decide)

/-- After damaging edge `(2, 5)` and pruning the subtree rooted at `5` from `fig3HalfTreeA`, the
glued signed tree achieves Perfect State Transfer at `α = 1 / 2` and all times `t = 12 * k + 6`. -/
theorem fig3TreeC_hasPST_periodic (k : ℕ) :
    (gluedSignedTree fig3TreeCHalfTree fig3TreeCRoot).HasPST (1 / 2)
      (gluedLeftRoot fig3TreeCHalfTree.graph fig3TreeCRoot)
      (gluedRightRoot fig3TreeCHalfTree.graph fig3TreeCRoot)
      (12 * k + 6) := by
  rw [show 12 * k + 6 = (4 * k + 2) * 3 by ring]
  exact prunedHalfTree_hasPST_roots_periodic fig3HalfTreeA_isAlternatingUniformSignedTree
    fig3_isChild_two_five fig3_isChild_two_six (by decide) k

end FaultTolerantPruning

end Papers.arxiv_2609_39890
