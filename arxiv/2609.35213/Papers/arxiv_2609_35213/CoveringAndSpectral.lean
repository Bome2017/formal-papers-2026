module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Covering
public import Papers.arxiv_2609_35213.Defs
public import Papers.arxiv_2609_35213.TreeBridgeDyck
public import Papers.arxiv_2609_35213.TreeReturns

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Universal Covering Tree, Path Lifting, and Direct Spectral Bounds

This module formalizes the rooted universal covering map from the $D$-regular tree $\mathbb{T}_D$
onto any locally finite $D$-regular graph $G$, the path-lifting geometry of bridges (Lemma
`lem:lifting`), and direct spectral return bounds on Ramanujan graphs from Itai Benjamini,
*Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), proved under standard Lean axioms.

## Main declarations

- **Universal covering map and unique walk lifting**:
  `universalTreeCover`, `universalTreeCover_root`, `universalTreeCoverHom`,
  `isStrongCovering_universalTreeCover`, `liftWalkEquiv`, `support_map_liftWalkEquiv`,
  `getVert_liftWalkEquiv`.
- **Low-girth exactness and Lemma `lem:lifting`**:
  `exists_backtrack_of_lt_girth`, `treeReturnProb_le_returnProb`, `returnProb_pos_of_even`,
  `returnProb_eq_treeReturnProb_of_lt_girth`, `firstReturnProb_eq_treeFirstReturnProb_of_lt_girth`,
  `liftedWalk`, `closedLiftEvent`, `liftedMaxDist`, `treeBallRadius`, `closedLiftToTreeBridge`,
  `bridgeProb_closedLiftEvent`, `bridgeProb_closedLiftEvent_inter`,
  `bridgeMaxDist_bounds_of_notMem_closedLiftEvent`, `bridgeMaxDist_le_liftedMaxDist`,
  `bridgeMaxDist_eq_liftedMaxDist_of_le`, `pow_treeBallRadius_le_card`.
- **Direct spectral return decomposition and bounds**:
  `nontrivialEigIndices`, `returnProb_sub_trivialSpectralTerm_eq`,
  `abs_normAdjEigenvalue_le_of_mem_nontrivial`,
  `abs_returnProb_sub_trivialSpectralTerm_le_pow`, `stationaryWeight_le_returnProb_of_even`,
  `returnProb_sub_stationaryWeight_le_of_even`, `returnProb_le_stationaryWeight_add_pow`.

## Source correspondence

Corresponds to Section 3 (low-girth lifting exactness) and Section 4 (`\label{lem:lifting}`,
`\label{eq:closedliftweight}`, `\label{eq:liftgeometry}`, and the injective ball bound on lines
644--646), plus the direct Ramanujan spectral decomposition used in Sections 3 and 8 of
`R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph PaperLib.SimpleGraph
open scoped Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Rooted Universal Covering Map and Unique Walk Lifting -/

section UniversalCovering

private noncomputable def rootNeighborEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) :
    Fin (k + 1) ≃ G.neighborSet o := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_fin, G.card_neighborSet_eq_degree, hreg o]

private noncomputable def nonParentNeighborEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (x y : V) (hxy : G.Adj x y) :
    Fin k ≃ {z : V // G.Adj x z ∧ z ≠ y} := by
  classical
  have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
  have hcard : ((G.neighborFinset x).erase y).card = k := by
    rw [Finset.card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree, hreg x,
      Nat.add_sub_cancel]
  let e₁ : Fin k ≃ {z : V // z ∈ (G.neighborFinset x).erase y} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
  exact e₁.trans (Equiv.subtypeEquivRight fun z ↦ by
    rw [Finset.mem_erase, G.mem_neighborFinset, and_comm])

private noncomputable def branchCoverAux {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) (j : Fin (k + 1)) :
    List (Fin k) → {xy : V × V // G.Adj xy.1 xy.2}
  | [] =>
    let nb := rootNeighborEquiv hreg o j
    ⟨(nb.1, o), nb.2.symm⟩
  | c :: l =>
    let prev := branchCoverAux hreg o j l
    let nb := nonParentNeighborEquiv hreg prev.1.1 prev.1.2 prev.2 c
    ⟨(nb.1, prev.1.1), nb.2.1.symm⟩

private noncomputable def branchCover {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) : RegularTreeBranch k → V
  | .base => o
  | .branch j l => (branchCoverAux hreg o j l).1.1

private lemma branchCover_parent_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) (j : Fin (k + 1)) (l : List (Fin k))
    {p : RegularTreeBranch k} (hp : (RegularTreeBranch.branch j l).parent = some p) :
    (branchCoverAux hreg o j l).1.2 = branchCover hreg o p := by
  cases l with
  | nil =>
    rw [RegularTreeBranch.parent_branch_nil, Option.some.injEq] at hp
    subst hp; rfl
  | cons c l' =>
    rw [RegularTreeBranch.parent_branch_cons, Option.some.injEq] at hp
    subst hp; rfl

private lemma branchCover_adj_of_parent_eq_some {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) {u v : RegularTreeBranch k}
    (h : v.parent = some u) :
    G.Adj (branchCover hreg o u) (branchCover hreg o v) := by
  cases v with
  | base => simp at h
  | branch j l =>
    have hp := branchCover_parent_eq hreg o j l h
    exact (hp ▸ (branchCoverAux hreg o j l).2).symm

private lemma branchCover_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) {u v : RegularTreeBranch k}
    (h : (regularTreeBranchGraph k).Adj u v) :
    G.Adj (branchCover hreg o u) (branchCover hreg o v) := by
  rcases regularTreeBranchGraph_adj.mp h with hvu | huv
  · exact branchCover_adj_of_parent_eq_some hreg o hvu
  · exact (branchCover_adj_of_parent_eq_some hreg o huv).symm

private lemma isStrongCovering_branchCover {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hreg : G.IsRegularOfDegree (k + 1)) (o : V) :
    IsStrongCovering (regularTreeBranchGraph k) G (branchCover hreg o) := by
  rw [isStrongCovering_iff]
  refine ⟨fun x y hxy ↦ branchCover_adj hreg o hxy, fun u w huw ↦ ?_⟩
  cases u with
  | base =>
    change G.Adj o w at huw
    let j := (rootNeighborEquiv hreg o).symm ⟨w, huw⟩
    have hj_val : rootNeighborEquiv hreg o j = ⟨w, huw⟩ :=
      (rootNeighborEquiv hreg o).apply_symm_apply ⟨w, huw⟩
    refine ⟨.branch j [], ⟨by simp, congrArg Subtype.val hj_val⟩, fun v ⟨hadj, hv⟩ ↦ ?_⟩
    rw [regularTreeBranchGraph_adj, RegularTreeBranch.parent_base] at hadj
    rcases hadj with hvp | hcontra
    · cases v with
      | base => simp at hvp
      | branch j' l' =>
        cases l' with
        | nil =>
          have hj' : rootNeighborEquiv hreg o j' = rootNeighborEquiv hreg o j :=
            Subtype.ext (hv.trans (congrArg Subtype.val hj_val).symm)
          rw [(rootNeighborEquiv hreg o).injective hj']
        | cons _ _ => simp at hvp
    · simp at hcontra
  | branch j l =>
    let cur := branchCoverAux hreg o j l
    let p : RegularTreeBranch k := match l with | [] => .base | _ :: l' => .branch j l'
    have hup : (RegularTreeBranch.branch j l).parent = some p := by cases l <;> rfl
    have hp_val : branchCover hreg o p = cur.1.2 := (branchCover_parent_eq hreg o j l hup).symm
    change G.Adj cur.1.1 w at huw
    by_cases hwy : w = cur.1.2
    · refine ⟨p, ⟨regularTreeBranchGraph_adj.mpr (Or.inr hup), hp_val.trans hwy.symm⟩,
        fun v ⟨hadj, hv⟩ ↦ ?_⟩
      rcases regularTreeBranchGraph_adj.mp hadj with hvu | huv
      · cases v with
        | base => simp at hvu
        | branch j' l' =>
          cases l' with
          | nil => simp at hvu
          | cons c l'' =>
            rw [RegularTreeBranch.parent_branch_cons, Option.some.injEq,
              RegularTreeBranch.branch.injEq] at hvu
            rcases hvu with ⟨rfl, rfl⟩
            have hne := (nonParentNeighborEquiv hreg cur.1.1 cur.1.2 cur.2 c).2.2
            exact False.elim (hne (hv.trans hwy))
      · exact Option.some.inj (huv.symm.trans hup)
    · let e := nonParentNeighborEquiv hreg cur.1.1 cur.1.2 cur.2
      let c := e.symm ⟨w, huw, hwy⟩
      have hc_val : e c = ⟨w, huw, hwy⟩ := e.apply_symm_apply ⟨w, huw, hwy⟩
      refine ⟨.branch j (c :: l), ⟨by simp, congrArg Subtype.val hc_val⟩, fun v ⟨hadj, hv⟩ ↦ ?_⟩
      rcases regularTreeBranchGraph_adj.mp hadj with hvu | huv
      · cases v with
        | base => simp at hvu
        | branch j' l' =>
          cases l' with
          | nil => simp at hvu
          | cons c' l'' =>
            rw [RegularTreeBranch.parent_branch_cons, Option.some.injEq,
              RegularTreeBranch.branch.injEq] at hvu
            rcases hvu with ⟨rfl, rfl⟩
            have hc' : e c' = e c := Subtype.ext (hv.trans (congrArg Subtype.val hc_val).symm)
            rw [e.injective hc']
      · obtain rfl : v = p := Option.some.inj (huv.symm.trans hup)
        exact False.elim (hwy (hv.symm.trans hp_val))

/-- Rooted universal covering map $\pi : \mathbb{T}_D \to G$ sending `regularTreeRoot D` to `o` on
any locally finite $D$-regular graph $G$ with $1 \le D$. -/
noncomputable def universalTreeCover {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) : RegularTreeVertex D → V :=
  match D, hreg, hD with
  | 0, _, hD => False.elim (by omega)
  | _ + 1, hreg, _ => branchCover hreg o

/-- The universal covering map sends `regularTreeRoot D` to the base vertex `o`. -/
@[simp, grind =]
theorem universalTreeCover_root {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) :
    universalTreeCover hreg hD o (regularTreeRoot D) = o := by
  cases D with
  | zero => omega
  | succ k => rfl

/-- `universalTreeCover` preserves adjacency strictly and therefore defines a graph homomorphism
`regularTreeGraph D →g G`. -/
noncomputable def universalTreeCoverHom {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) : regularTreeGraph D →g G where
  toFun := universalTreeCover hreg hD o
  map_rel' := by
    cases D with
    | zero => omega
    | succ k =>
      intro x y hxy
      rw [regularTreeGraph_succ] at hxy
      exact branchCover_adj hreg o hxy

/-- Underlying vertex map of `universalTreeCoverHom`. -/
@[simp, grind =]
theorem coe_universalTreeCoverHom {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) :
    (universalTreeCoverHom hreg hD o : RegularTreeVertex D → V) =
      universalTreeCover hreg hD o := by rfl

/-- `universalTreeCover` is a strong covering map from `regularTreeGraph D` onto `G`. -/
theorem isStrongCovering_universalTreeCover {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) :
    IsStrongCovering (regularTreeGraph D) G (universalTreeCover hreg hD o) := by
  cases D with
  | zero => omega
  | succ k =>
    rw [regularTreeGraph_succ]
    exact isStrongCovering_branchCover hreg o

private lemma length_eq_of_support_map_eq {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {x y : V} {u v : W} {q : G.Walk x y} {p : H.Walk u v} {π : V → W}
    (h : q.support.map π = p.support) : q.length = p.length := by
  have hlen := congrArg List.length h
  rw [List.length_map, Walk.length_support, Walk.length_support] at hlen
  omega

private lemma end_eq_of_support_map_eq {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {x y : V} {u v : W} {q : G.Walk x y} {p : H.Walk u v} {π : V → W}
    (h : q.support.map π = p.support) : π y = v := by
  have hlast : (q.support.map π).getLast? = p.support.getLast? := congrArg List.getLast? h
  rw [List.getLast?_map, List.getLast?_eq_some_getLast q.support_ne_nil,
    List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support, Walk.getLast_support,
    Option.map_some, Option.some.injEq] at hlast
  exact hlast

private lemma sigma_walkOfLength_ext {V : Type*} {G : SimpleGraph V} {o : V} {r : ℕ}
    {vw₁ vw₂ : Σ v : V, WalkOfLength G o v r} (hv : vw₁.1 = vw₂.1)
    (hsupp : vw₁.2.val.support = vw₂.2.val.support) : vw₁ = vw₂ := by
  obtain ⟨v₁, w₁⟩ := vw₁
  obtain ⟨v₂, w₂⟩ := vw₂
  dsimp only at hv hsupp
  subst hv
  exact Sigma.ext rfl (heq_of_eq (WalkOfLength.ext (Walk.ext_support hsupp)))

private lemma treeWalk_ext {D r : ℕ} {tw₁ tw₂ : TreeWalk D r} (hy : tw₁.endpoint = tw₂.endpoint)
    (hsupp : tw₁.walk.support = tw₂.walk.support) : tw₁ = tw₂ :=
  TreeWalk.ext_support hy hsupp

private noncomputable def projectTreeWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ)
    (yq : TreeWalk D r) : Σ v : V, WalkOfLength G o v r :=
  have hroot : universalTreeCoverHom hreg hD o (regularTreeRoot D) = o := by
    rw [coe_universalTreeCoverHom, universalTreeCover_root]
  ⟨universalTreeCover hreg hD o yq.endpoint,
    WalkOfLength.mk ((yq.walk.map (universalTreeCoverHom hreg hD o)).copy hroot
      (congrFun (coe_universalTreeCoverHom hreg hD o) yq.endpoint))
      (by rw [Walk.length_copy, Walk.length_map, yq.length_eq])⟩

private lemma support_projectTreeWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) (yq : TreeWalk D r) :
    (projectTreeWalk hreg hD o r yq).2.val.support =
      yq.walk.support.map (universalTreeCover hreg hD o) := by
  dsimp only [projectTreeWalk]
  rw [WalkOfLength.val_mk, Walk.support_copy, Walk.support_map, coe_universalTreeCoverHom]

/-- Canonical walk-lifting bijection between length-`r` walks in `G` starting at `o` and length-`r`
walks in `regularTreeGraph D` starting at `regularTreeRoot D`. -/
noncomputable def liftWalkEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) :
    (Σ v : V, WalkOfLength G o v r) ≃ TreeWalk D r where
  toFun vw :=
    let hex := (isStrongCovering_universalTreeCover hreg hD o).existsUnique_walk_lift vw.2.val
      (universalTreeCover_root hreg hD o)
    let yq := hex.exists.choose
    ⟨yq.1, yq.2, (length_eq_of_support_map_eq hex.exists.choose_spec).trans vw.2.length_val⟩
  invFun := projectTreeWalk hreg hD o r
  left_inv vw := by
    dsimp only
    set hex := (isStrongCovering_universalTreeCover hreg hD o).existsUnique_walk_lift vw.2.val
      (universalTreeCover_root hreg hD o)
    have hspec :
        hex.exists.choose.2.support.map (universalTreeCover hreg hD o) = vw.2.val.support :=
      hex.exists.choose_spec
    apply sigma_walkOfLength_ext
    · dsimp only [projectTreeWalk]
      exact end_eq_of_support_map_eq hspec
    · rw [support_projectTreeWalk]
      exact hspec
  right_inv yq := by
    dsimp only
    let p := (projectTreeWalk hreg hD o r yq).2.val
    set hex := (isStrongCovering_universalTreeCover hreg hD o).existsUnique_walk_lift p
      (universalTreeCover_root hreg hD o)
    have hsupp : yq.walk.support.map (universalTreeCover hreg hD o) = p.support :=
      (support_projectTreeWalk hreg hD o r yq).symm
    have huniq : hex.exists.choose = ⟨yq.endpoint, yq.walk⟩ :=
      hex.unique hex.exists.choose_spec hsupp
    apply treeWalk_ext
    · dsimp only
      exact congrArg Sigma.fst huniq
    · dsimp only
      exact congrArg (fun z : Σ y : RegularTreeVertex D, _ ↦ z.2.support) huniq

/-- Endpoint of `(liftWalkEquiv hreg hD o r).symm yq`. -/
@[simp, grind =]
theorem liftWalkEquiv_symm_fst {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) (yq : TreeWalk D r) :
    ((liftWalkEquiv hreg hD o r).symm yq).1 = universalTreeCover hreg hD o yq.endpoint := by rfl

/-- Support of `(liftWalkEquiv hreg hD o r).symm yq`. -/
@[simp, grind =]
theorem support_liftWalkEquiv_symm {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) (yq : TreeWalk D r) :
    ((liftWalkEquiv hreg hD o r).symm yq).2.val.support =
      yq.walk.support.map (universalTreeCover hreg hD o) :=
  support_projectTreeWalk hreg hD o r yq

/-- Vertices along `(liftWalkEquiv hreg hD o r).symm yq`. -/
@[simp, grind =]
theorem getVert_liftWalkEquiv_symm {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) (yq : TreeWalk D r) (j : ℕ) :
    ((liftWalkEquiv hreg hD o r).symm yq).2.val.getVert j =
      universalTreeCover hreg hD o (yq.walk.getVert j) := by
  change (projectTreeWalk hreg hD o r yq).2.val.getVert j = _
  dsimp only [projectTreeWalk]
  rw [WalkOfLength.val_mk, Walk.getVert_copy, Walk.getVert_map, coe_universalTreeCoverHom]

/-- Projecting the support of `liftWalkEquiv hreg hD o r vw` via `universalTreeCover` recovers the
support of `vw.2.val`. -/
@[simp, grind =]
theorem support_map_liftWalkEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ)
    (vw : Σ v : V, WalkOfLength G o v r) :
    (liftWalkEquiv hreg hD o r vw).walk.support.map (universalTreeCover hreg hD o) =
      vw.2.val.support := by
  have h := support_liftWalkEquiv_symm hreg hD o r (liftWalkEquiv hreg hD o r vw)
  rw [(liftWalkEquiv hreg hD o r).symm_apply_apply] at h
  exact h.symm

/-- The endpoint of `liftWalkEquiv hreg hD o r vw` projects to `vw.1`. -/
@[simp, grind =]
theorem universalTreeCover_liftWalkEquiv_fst {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ)
    (vw : Σ v : V, WalkOfLength G o v r) :
    universalTreeCover hreg hD o (liftWalkEquiv hreg hD o r vw).endpoint = vw.1 :=
  end_eq_of_support_map_eq (support_map_liftWalkEquiv hreg hD o r vw)

/-- Every vertex along `liftWalkEquiv hreg hD o r vw` projects to the corresponding vertex along
`vw.2.val`. -/
@[simp, grind =]
theorem getVert_liftWalkEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ)
    (vw : Σ v : V, WalkOfLength G o v r) (j : ℕ) :
    universalTreeCover hreg hD o ((liftWalkEquiv hreg hD o r vw).walk.getVert j) =
      vw.2.val.getVert j := by
  have h := (getVert_liftWalkEquiv_symm hreg hD o r (liftWalkEquiv hreg hD o r vw) j).symm
  have hinv := (liftWalkEquiv hreg hD o r).symm_apply_apply vw
  exact h.trans (congrArg (fun x : Σ v : V, WalkOfLength G o v r ↦ x.2.val.getVert j) hinv)

end UniversalCovering

/-! ### 2. No-Backtrack Cycle Lemma, Low-Girth Exactness, and Lemma `lem:lifting` -/

section LiftingLemma

private lemma adj_getVert_succ {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {k : ℕ} (hk : k < p.length) : G.Adj (p.getVert k) (p.getVert (k + 1)) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hadj _ ih =>
    cases k with
    | zero => simpa using hadj
    | succ k' => exact ih (by simpa using hk)

private lemma getVert_take_of_le {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {n k : ℕ} (hk : k ≤ n) : (p.take n).getVert k = p.getVert k := by
  induction p generalizing n k with
  | nil => rfl
  | cons hadj q ih =>
    cases n with
    | zero =>
      obtain rfl : k = 0 := by omega
      rfl
    | succ n' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih (by omega)

private lemma isCycle_cons_of_isPath_of_two_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) {q : G.Walk v u} (hq : q.IsPath) (hlen : 2 ≤ q.length) :
    (Walk.cons h q).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hq, fun he ↦ ?_⟩
  cases q with
  | nil => simp at hlen
  | @cons _ w _ hvw q' =>
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv, _⟩ | ⟨rfl, _⟩
      · exact h.ne huv
      · have hnil : q'.Nil := Walk.isPath_iff_nil.mp hq.1
        rw [Walk.length_cons, Walk.length_eq_zero_iff.mpr hnil] at hlen
        omega
    · rw [Sym2.eq_swap] at hmem
      exact hq.2 (q'.fst_mem_support_of_mem_edges hmem)

private lemma exists_backtrack_of_lt_egirth {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hlen_pos : 1 ≤ p.length) (hlt : (p.length : ℕ∞) < G.egirth) :
    ∃ k : ℕ, k + 2 ≤ p.length ∧ p.getVert k = p.getVert (k + 2) := by
  classical
  by_contra! hnobt
  let P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ ∃ i : ℕ, i + d ≤ p.length ∧ p.getVert i = p.getVert (i + d)
  have hexP : ∃ d : ℕ, P d :=
    ⟨p.length, hlen_pos, 0, by omega, by simp⟩
  let d := Nat.find hexP
  obtain ⟨hd1, i, hid, heq⟩ : P d := Nat.find_spec hexP
  have hd_ne_one : d ≠ 1 := by
    intro hd_eq
    rw [hd_eq] at heq hid
    exact (adj_getVert_succ p (by omega : i < p.length)).ne heq
  have hd_ne_two : d ≠ 2 := by
    intro hd_eq
    rw [hd_eq] at heq hid
    exact hnobt i hid heq
  have hd3 : 3 ≤ d := by omega
  let sub : G.Walk (p.getVert i) (p.getVert i) :=
    ((p.drop i).take d).copy rfl ((p.drop_getVert i d).trans heq.symm)
  have hsub_len : sub.length = d := by
    simp only [sub, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hsub_vert : ∀ k ≤ d, sub.getVert k = p.getVert (i + k) := by
    intro k hk
    simp only [sub, Walk.getVert_copy]
    rw [getVert_take_of_le _ hk, Walk.drop_getVert]
  cases hsub : sub with
  | nil =>
    rw [hsub, Walk.length_nil] at hsub_len
    omega
  | @cons _ w _ hadj q =>
    have hq_len : q.length = d - 1 := by
      rw [hsub, Walk.length_cons] at hsub_len; omega
    have hq_path : q.IsPath := by
      rw [Walk.isPath_iff_injective_get_support]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have ha_le : a ≤ q.length := by rw [Walk.length_support] at ha; omega
      have hb_le : b ≤ q.length := by rw [Walk.length_support] at hb; omega
      have hga : q.support.get ⟨a, ha⟩ = q.getVert a :=
        (q.getVert_eq_support_getElem ha_le).symm
      have hgb : q.support.get ⟨b, hb⟩ = q.getVert b :=
        (q.getVert_eq_support_getElem hb_le).symm
      have hab' : q.getVert a = q.getVert b := hga.symm.trans (hab.trans hgb)
      have hqa : q.getVert a = p.getVert (i + (a + 1)) := by
        have := hsub_vert (a + 1) (by omega)
        rwa [hsub, Walk.getVert_cons_succ] at this
      have hqb : q.getVert b = p.getVert (i + (b + 1)) := by
        have := hsub_vert (b + 1) (by omega)
        rwa [hsub, Walk.getVert_cons_succ] at this
      rw [hqa, hqb] at hab'
      rcases lt_trichotomy a b with hlt_ab | rfl | hgt_ab
      · exfalso
        refine Nat.find_min hexP (m := b - a) (by omega) ⟨by omega, i + a + 1, by omega, ?_⟩
        convert hab' using 2; omega
      · rfl
      · exfalso
        refine Nat.find_min hexP (m := a - b) (by omega) ⟨by omega, i + b + 1, by omega, ?_⟩
        convert hab'.symm using 2; omega
    have hcyc : (Walk.cons hadj q).IsCycle :=
      isCycle_cons_of_isPath_of_two_le hadj hq_path (by omega)
    have hegirth : G.egirth ≤ (d : ℕ∞) := by
      simpa [← hsub, hsub_len] using hcyc.egirth_le_length
    have hd_le : (d : ℕ∞) ≤ (p.length : ℕ∞) := by exact_mod_cast (by omega : d ≤ p.length)
    exact not_lt_of_ge (hegirth.trans hd_le) hlt

/-- Any nontrivial closed walk in a non-acyclic simple graph of length strictly below `G.girth`
contains an immediate backtrack. -/
theorem exists_backtrack_of_lt_girth {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (hlen_pos : 1 ≤ p.length) (hlt : p.length < G.girth) (hacyc : ¬ G.IsAcyclic) :
    ∃ k : ℕ, k + 2 ≤ p.length ∧ p.getVert k = p.getVert (k + 2) := by
  have heg : (G.girth : ℕ∞) = G.egirth := ENat.natCast_toNat (G.egirth_eq_top.not.mpr hacyc)
  exact exists_backtrack_of_lt_egirth p hlen_pos (heg ▸ Nat.cast_lt.mpr hlt)

private lemma eq_of_universalTreeCover_eq_of_lt_girth {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V)
    (hacyc : ¬ G.IsAcyclic) :
    ∀ (n : ℕ) {x y : RegularTreeVertex D} (q : (regularTreeGraph D).Walk x y),
      q.length = n → n < G.girth →
      universalTreeCover hreg hD o x = universalTreeCover hreg hD o y → x = y := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y q hqn hn_lt hπeq
    rcases eq_or_ne n 0 with rfl | hn_pos
    · cases q with
      | nil => rfl
      | cons _ _ => simp at hqn
    · by_cases hbt : ∃ k : ℕ, k + 2 ≤ q.length ∧ q.getVert k = q.getVert (k + 2)
      · obtain ⟨k, hk, hkeq⟩ := hbt
        let q' : (regularTreeGraph D).Walk x y :=
          (q.take k).append ((q.drop (k + 2)).copy hkeq.symm rfl)
        have hq'_len : q'.length = n - 2 := by
          simp only [q', Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length,
            hqn]
          omega
        exact ih (n - 2) (by omega) q' hq'_len (by omega) hπeq
      · push Not at hbt
        have hhom_eq : universalTreeCoverHom hreg hD o y = universalTreeCoverHom hreg hD o x := by
          simpa [coe_universalTreeCoverHom] using hπeq.symm
        let p : G.Walk (universalTreeCoverHom hreg hD o x) (universalTreeCoverHom hreg hD o x) :=
          (q.map (universalTreeCoverHom hreg hD o)).copy rfl hhom_eq
        have hp_len : p.length = n := by simp [p, hqn]
        obtain ⟨k, hk, hkeq⟩ := exists_backtrack_of_lt_girth p (by omega) (by omega) hacyc
        rw [hp_len] at hk
        simp only [p, Walk.getVert_copy, Walk.getVert_map, coe_universalTreeCoverHom] at hkeq
        have hadj₁ : (regularTreeGraph D).Adj (q.getVert (k + 1)) (q.getVert k) :=
          (adj_getVert_succ q (by omega)).symm
        have hadj₂ : (regularTreeGraph D).Adj (q.getVert (k + 1)) (q.getVert (k + 2)) :=
          adj_getVert_succ q (by omega)
        have hGadj : G.Adj (universalTreeCover hreg hD o (q.getVert (k + 1)))
            (universalTreeCover hreg hD o (q.getVert k)) := by
          simpa [coe_universalTreeCoverHom] using (universalTreeCoverHom hreg hD o).map_rel hadj₁
        have huniq := (isStrongCovering_iff.mp
          (isStrongCovering_universalTreeCover hreg hD o)).2 (q.getVert (k + 1))
          (universalTreeCover hreg hD o (q.getVert k)) hGadj
        have hqeq : q.getVert k = q.getVert (k + 2) :=
          huniq.unique ⟨hadj₁, rfl⟩ ⟨hadj₂, hkeq.symm⟩
        exact False.elim (hbt k (by omega) hqeq)

private noncomputable def closedTreeWalkToWalkOfLength {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ)
    (w : {q : TreeWalk D m // q.endpoint = regularTreeRoot D}) : WalkOfLength G o o m :=
  let vq := (liftWalkEquiv hreg hD o m).symm w.1
  have hv : vq.1 = o := by
    rw [liftWalkEquiv_symm_fst, w.2, universalTreeCover_root]
  WalkOfLength.mk (vq.2.val.copy rfl hv) (by simp)

private lemma support_closedTreeWalkToWalkOfLength {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ)
    (w : {q : TreeWalk D m // q.endpoint = regularTreeRoot D}) :
    (closedTreeWalkToWalkOfLength hreg hD o m w).val.support =
      w.1.walk.support.map (universalTreeCover hreg hD o) := by
  dsimp only [closedTreeWalkToWalkOfLength]
  rw [WalkOfLength.val_mk, Walk.support_copy, support_liftWalkEquiv_symm]

private lemma getVert_closedTreeWalkToWalkOfLength {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ)
    (w : {q : TreeWalk D m // q.endpoint = regularTreeRoot D}) (k : ℕ) :
    (closedTreeWalkToWalkOfLength hreg hD o m w).val.getVert k =
      universalTreeCover hreg hD o (w.1.walk.getVert k) := by
  dsimp only [closedTreeWalkToWalkOfLength]
  rw [WalkOfLength.val_mk, Walk.getVert_copy, getVert_liftWalkEquiv_symm]

private lemma liftWalkEquiv_closedTreeWalkToWalkOfLength {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ)
    (w : {q : TreeWalk D m // q.endpoint = regularTreeRoot D}) :
    liftWalkEquiv hreg hD o m ⟨o, closedTreeWalkToWalkOfLength hreg hD o m w⟩ = w.1 := by
  have hv : ((liftWalkEquiv hreg hD o m).symm w.1).1 = o := by
    rw [liftWalkEquiv_symm_fst, w.2, universalTreeCover_root]
  have hpair : (⟨o, closedTreeWalkToWalkOfLength hreg hD o m w⟩ :
      Σ v : V, WalkOfLength G o v m) = (liftWalkEquiv hreg hD o m).symm w.1 := by
    refine sigma_walkOfLength_ext hv.symm ?_
    rw [support_closedTreeWalkToWalkOfLength, support_liftWalkEquiv_symm]
  rw [hpair, (liftWalkEquiv hreg hD o m).apply_symm_apply]

private lemma injective_closedTreeWalkToWalkOfLength {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    Function.Injective (closedTreeWalkToWalkOfLength hreg hD o m) := by
  intro w₁ w₂ heq
  apply Subtype.ext
  rw [← liftWalkEquiv_closedTreeWalkToWalkOfLength hreg hD o m w₁,
    ← liftWalkEquiv_closedTreeWalkToWalkOfLength hreg hD o m w₂, heq]

/-- Projection of closed walks on `regularTreeGraph D` into `G` gives the universal lower bound
$t_m \le u_N(m)$ for all $m \in \mathbb{N}$. -/
theorem treeReturnProb_le_returnProb {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    treeReturnProb D m ≤ returnProb G o m := by
  rw [treeReturnProb_def, returnProb_eq_walkCount_div hreg hD, walkCount_def]
  gcongr
  rw [treeReturnCount_eq_card_closed_treeWalk]
  exact Fintype.card_le_of_injective _ (injective_closedTreeWalkToWalkOfLength hreg hD o m)

/-- On any $D$-regular graph with $1 \le D$, the return probability at any even step count $m$ is
strictly positive. -/
theorem returnProb_pos_of_even {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ} (hm : Even m) :
    0 < returnProb G o m := by
  have : Nonempty (WalkOfLength G o o m) := nonempty_walkOfLength_self_even hreg hD o hm
  rw [returnProb_eq_walkCount_div hreg hD, walkCount_def]
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)

/-- Below the girth (`r < G.girth`), every closed walk in `G` lifts to a closed walk on
`regularTreeGraph D`, so `returnProb G o r = treeReturnProb D r`. -/
theorem returnProb_eq_treeReturnProb_of_lt_girth {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V)
    (hacyc : ¬ G.IsAcyclic) {r : ℕ} (hr : r < G.girth) :
    returnProb G o r = treeReturnProb D r := by
  apply le_antisymm _ (treeReturnProb_le_returnProb hreg hD o r)
  rw [treeReturnProb_def, returnProb_eq_walkCount_div hreg hD, walkCount_def]
  gcongr
  rw [treeReturnCount_eq_card_closed_treeWalk]
  refine Fintype.card_le_of_injective
    (fun w : WalkOfLength G o o r ↦
      ⟨liftWalkEquiv hreg hD o r ⟨o, w⟩, ?_⟩) ?_
  · symm
    refine eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc r
      (liftWalkEquiv hreg hD o r ⟨o, w⟩).walk
      (liftWalkEquiv hreg hD o r ⟨o, w⟩).length_eq hr ?_
    rw [universalTreeCover_root, universalTreeCover_liftWalkEquiv_fst]
  · intro w₁ w₂ heq
    have h := (liftWalkEquiv hreg hD o r).injective (Subtype.ext_iff.mp heq)
    exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- Below the girth (`r < G.girth`), first-return probabilities in `G` coincide with those on
`regularTreeGraph D`: `firstReturnProb G o D r = treeFirstReturnProb D r`. -/
theorem firstReturnProb_eq_treeFirstReturnProb_of_lt_girth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (o : V) (hacyc : ¬ G.IsAcyclic) {r : ℕ} (hr : r < G.girth) :
    firstReturnProb G o D r = treeFirstReturnProb D r := by
  classical
  rw [firstReturnProb_def, treeFirstReturnProb_def, treeFirstReturnCount_def]
  congr 2
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ ↦ by
        rw [Finset.mem_filter] at hw
        have hcls : (liftWalkEquiv hreg hD o r ⟨o, w⟩).endpoint = regularTreeRoot D := by
          symm
          refine eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc r
            (liftWalkEquiv hreg hD o r ⟨o, w⟩).walk
            (liftWalkEquiv hreg hD o r ⟨o, w⟩).length_eq hr ?_
          rw [universalTreeCover_root, universalTreeCover_liftWalkEquiv_fst]
        refine ⟨(liftWalkEquiv hreg hD o r ⟨o, w⟩).walk.copy rfl hcls, ?_⟩
        rw [mem_treeFirstReturnWalks]
        have hr_pos : 0 < r := by
          have := hw.2.1; rw [w.length_val] at this; omega
        refine ⟨by simp [(liftWalkEquiv hreg hD o r ⟨o, w⟩).length_eq], hr_pos,
          fun j hj0 hjr hj_eq ↦ ?_⟩
        rw [Walk.getVert_copy] at hj_eq
        have hproj := getVert_liftWalkEquiv hreg hD o r ⟨o, w⟩ j
        rw [hj_eq, universalTreeCover_root] at hproj
        exact hw.2.2 j hj0 (by rw [w.length_val]; exact hjr) hproj.symm
      invFun := fun ⟨q, hq⟩ ↦ by
        rw [mem_treeFirstReturnWalks] at hq
        let tw : TreeWalk D r := ⟨regularTreeRoot D, q, hq.1⟩
        let w : WalkOfLength G o o r := closedTreeWalkToWalkOfLength hreg hD o r ⟨tw, rfl⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [isFirstReturn_def]
        refine ⟨by rw [w.length_val]; omega, fun k hk1 hkr hkeq ↦ ?_⟩
        rw [w.length_val] at hkr
        have hproj : universalTreeCover hreg hD o (q.getVert k) = o :=
          (getVert_closedTreeWalkToWalkOfLength hreg hD o r ⟨tw, rfl⟩ k).symm.trans hkeq
        have htake_len : (q.take k).length = k := by
          rw [Walk.take_length, hq.1, Nat.min_eq_left hkr.le]
        have hroot : regularTreeRoot D = q.getVert k :=
          eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc k (q.take k) htake_len
            (hkr.trans hr) ((universalTreeCover_root hreg hD o).trans hproj.symm)
        exact hq.2.2 k hk1 hkr hroot.symm
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext; ext1; apply Walk.ext_support
        rw [support_closedTreeWalkToWalkOfLength]
        dsimp only
        rw [Walk.support_copy, support_map_liftWalkEquiv]
      right_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext; apply Walk.ext_support
        have hround := liftWalkEquiv_closedTreeWalkToWalkOfLength hreg hD o r
          ⟨⟨regularTreeRoot D, q, (mem_treeFirstReturnWalks.mp hq).1⟩, rfl⟩
        dsimp only
        rw [Walk.support_copy]
        exact congrArg (fun x : TreeWalk D r ↦ x.walk.support) hround }

/-- Unique lift of a closed walk `w : WalkOfLength G o o m` to `TreeWalk D m` starting at
`regularTreeRoot D`. -/
noncomputable def liftedWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) : TreeWalk D m :=
  liftWalkEquiv hreg hD o m ⟨o, w⟩

/-- Definitional expansion of `liftedWalk`. -/
theorem liftedWalk_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) :
    liftedWalk hreg hD o w = liftWalkEquiv hreg hD o m ⟨o, w⟩ := by rfl

/-- Vertices along `liftedWalk hreg hD o w` project to vertices along `w.val`. -/
@[simp, grind =]
theorem getVert_liftedWalk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) (j : ℕ) :
    universalTreeCover hreg hD o ((liftedWalk hreg hD o w).walk.getVert j) =
      w.val.getVert j := by
  rw [liftedWalk_def]
  exact getVert_liftWalkEquiv hreg hD o m ⟨o, w⟩ j

/-- The closed-lift bridge event $\mathcal{C}_m = \{\widetilde{X}_m = \widetilde{o}\}$. -/
def closedLiftEvent {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    Set (WalkOfLength G o o m) :=
  {w | (liftedWalk hreg hD o w).endpoint = regularTreeRoot D}

/-- Definitional expansion of `closedLiftEvent`. -/
theorem closedLiftEvent_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    closedLiftEvent hreg hD o m =
      {w | (liftedWalk hreg hD o w).endpoint = regularTreeRoot D} := by rfl

/-- Membership characterization for `closedLiftEvent`. -/
@[simp, grind =]
theorem mem_closedLiftEvent_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    {hreg : G.IsRegularOfDegree D} {hD : 1 ≤ D} {o : V} {m : ℕ}
    {w : WalkOfLength G o o m} :
    w ∈ closedLiftEvent hreg hD o m ↔
      (liftedWalk hreg hD o w).endpoint = regularTreeRoot D := by rfl

/-- Maximum tree distance $\widetilde{H}_m = \max_{0 \le j \le m} d_{\mathbb{T}_D}(\widetilde{o},
\widetilde{X}_j)$ along the lifted walk of `w`. -/
noncomputable def liftedMaxDist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) : ℕ :=
  (Finset.range (m + 1)).sup fun j ↦
    (regularTreeGraph D).dist (regularTreeRoot D) ((liftedWalk hreg hD o w).walk.getVert j)

/-- Definitional expansion of `liftedMaxDist`. -/
theorem liftedMaxDist_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) :
    liftedMaxDist hreg hD o w =
      (Finset.range (m + 1)).sup fun j ↦
        (regularTreeGraph D).dist (regularTreeRoot D) ((liftedWalk hreg hD o w).walk.getVert j) :=
  by rfl

/-- Order characterization of `liftedMaxDist hreg hD o w ≤ k`. -/
@[simp, grind =]
theorem liftedMaxDist_le_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) (k : ℕ) :
    liftedMaxDist hreg hD o w ≤ k ↔
      ∀ j ≤ m, (regularTreeGraph D).dist (regularTreeRoot D)
        ((liftedWalk hreg hD o w).walk.getVert j) ≤ k := by
  rw [liftedMaxDist_def, Finset.sup_le_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    fun h j hj ↦ h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩

/-- Radius $R_N = \lfloor (g_N - 2) / 2 \rfloor$ of the injective tree ball in $G$. -/
noncomputable def treeBallRadius {V : Type*} (G : SimpleGraph V) : ℕ := (G.girth - 2) / 2

/-- Definitional expansion of `treeBallRadius`. -/
theorem treeBallRadius_def {V : Type*} (G : SimpleGraph V) :
    treeBallRadius G = (G.girth - 2) / 2 := by rfl

private noncomputable def closedLiftSubtypeEquiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ) :
    {w : WalkOfLength G o o m // w ∈ closedLiftEvent hreg hD o m} ≃
      {q : TreeWalk D m // q.endpoint = regularTreeRoot D} where
  toFun w := ⟨liftedWalk hreg hD o w.1, mem_closedLiftEvent_iff.mp w.2⟩
  invFun q :=
    ⟨closedTreeWalkToWalkOfLength hreg hD o m q, by
      rw [mem_closedLiftEvent_iff, liftedWalk_def, liftWalkEquiv_closedTreeWalkToWalkOfLength]
      exact q.2⟩
  left_inv w := by
    apply Subtype.ext; ext1; apply Walk.ext_support
    rw [support_closedTreeWalkToWalkOfLength]
    dsimp only
    rw [liftedWalk_def, support_map_liftWalkEquiv]
  right_inv q := by
    apply Subtype.ext
    dsimp only
    rw [liftedWalk_def, liftWalkEquiv_closedTreeWalkToWalkOfLength]

/-- Lemma `lem:lifting`, equation `\eqref{eq:closedliftweight}`: for every even bridge length `m`,
$\mathbb{P}^{\mathrm{br}}_{N,m}(\mathcal{C}_m) = t_m / u_N(m)$. -/
theorem bridgeProb_closedLiftEvent {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) :
    bridgeProb G o m (closedLiftEvent hreg hD o m) = treeReturnProb D m / returnProb G o m := by
  classical
  have hret : 0 < returnProb G o m := returnProb_pos_of_even hreg hD o hm
  rw [bridgeProb_eq_div_returnProb hreg hD o m hret.ne', treeReturnProb_def]
  congr 2
  exact_mod_cast (Fintype.card_subtype _).symm.trans
    ((Fintype.card_congr (closedLiftSubtypeEquiv hreg hD o m)).trans
      (treeReturnCount_eq_card_closed_treeWalk D m).symm)

/-- Canonical conversion of a closed-lift finite-graph bridge
`w ∈ closedLiftEvent hreg hD o (2 * n)` into the corresponding `2 * n`-step tree bridge
`TreeBridgeWalk D n`. -/
noncomputable def closedLiftToTreeBridge {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    {hreg : G.IsRegularOfDegree D} {hD : 1 ≤ D} {o : V} {n : ℕ}
    {w : WalkOfLength G o o (2 * n)} (hw : w ∈ closedLiftEvent hreg hD o (2 * n)) :
    TreeBridgeWalk D n :=
  TreeBridgeWalk.mk ((liftedWalk hreg hD o w).walk.copy rfl (mem_closedLiftEvent_iff.mp hw))
    ((Walk.length_copy _ _ _).trans (liftedWalk hreg hD o w).length_eq)

/-- Definitional expansion of `closedLiftToTreeBridge`. -/
theorem closedLiftToTreeBridge_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    {hreg : G.IsRegularOfDegree D} {hD : 1 ≤ D} {o : V} {n : ℕ}
    {w : WalkOfLength G o o (2 * n)} (hw : w ∈ closedLiftEvent hreg hD o (2 * n)) :
    closedLiftToTreeBridge hw =
      TreeBridgeWalk.mk ((liftedWalk hreg hD o w).walk.copy rfl (mem_closedLiftEvent_iff.mp hw))
        ((Walk.length_copy _ _ _).trans (liftedWalk hreg hD o w).length_eq) := by rfl

/-- The tree-bridge maximum distance of `closedLiftToTreeBridge hw` equals `liftedMaxDist`. -/
@[simp, grind =]
theorem treeBridgeMaxDist_closedLiftToTreeBridge {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} {hreg : G.IsRegularOfDegree D} {hD : 1 ≤ D} {o : V} {n : ℕ}
    {w : WalkOfLength G o o (2 * n)} (hw : w ∈ closedLiftEvent hreg hD o (2 * n)) :
    treeBridgeMaxDist (closedLiftToTreeBridge hw) = liftedMaxDist hreg hD o w := by
  apply le_antisymm
  · rw [treeBridgeMaxDist_le_iff]
    intro ⟨j, hj⟩
    rw [closedLiftToTreeBridge_def, TreeBridgeWalk.val_mk, Walk.getVert_copy, liftedMaxDist_def]
    exact Finset.le_sup (f := fun k ↦ (regularTreeGraph D).dist (regularTreeRoot D)
      ((liftedWalk hreg hD o w).walk.getVert k)) (Finset.mem_range.mpr hj)
  · rw [liftedMaxDist_le_iff]
    intro j hj
    rw [le_treeBridgeMaxDist_iff]
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩,
      by rw [closedLiftToTreeBridge_def, TreeBridgeWalk.val_mk, Walk.getVert_copy]⟩

private noncomputable def closedLiftEquivTreeBridge {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (n : ℕ) :
    {w : WalkOfLength G o o (2 * n) // w ∈ closedLiftEvent hreg hD o (2 * n)} ≃
      TreeBridgeWalk D n :=
  (closedLiftSubtypeEquiv hreg hD o (2 * n)).trans
    { toFun := fun ⟨⟨_, p, hp⟩, hv⟩ ↦
        TreeBridgeWalk.mk (p.copy rfl hv) ((Walk.length_copy _ _ _).trans hp)
      invFun := fun w ↦ ⟨⟨regularTreeRoot D, w.val, w.length_val⟩, rfl⟩
      left_inv := fun ⟨⟨_, _, _⟩, hv⟩ ↦ by dsimp only at hv; cases hv; rfl
      right_inv := fun _ ↦ TreeBridgeWalk.ext rfl }

/-- Lemma `lem:lifting` (conditional law): conditioned on `closedLiftEvent`, the lifted bridge
`closedLiftToTreeBridge` has the exact uniform `2 * n`-step tree-bridge law `treeBridgeProb D n`. -/
theorem bridgeProb_closedLiftEvent_inter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (n : ℕ)
    (P : TreeBridgeWalk D n → Prop) :
    bridgeProb G o (2 * n)
        {w | ∃ hw : w ∈ closedLiftEvent hreg hD o (2 * n), P (closedLiftToTreeBridge hw)} =
      bridgeProb G o (2 * n) (closedLiftEvent hreg hD o (2 * n)) * treeBridgeProb D n P := by
  classical
  have : Nonempty (TreeBridgeWalk D n) := nonempty_treeBridgeWalk hD n
  have hcard_pos : (0 : ℝ) < Fintype.card (TreeBridgeWalk D n) := Nat.cast_pos.mpr Fintype.card_pos
  let e := closedLiftEquivTreeBridge hreg hD o n
  have he_apply : ∀ (w : WalkOfLength G o o (2 * n)) (hw : w ∈ closedLiftEvent hreg hD o (2 * n)),
      e ⟨w, hw⟩ = closedLiftToTreeBridge hw := fun _ _ ↦ rfl
  let E : Set (WalkOfLength G o o (2 * n)) :=
    {w | ∃ hw : w ∈ closedLiftEvent hreg hD o (2 * n), P (closedLiftToTreeBridge hw)}
  have hcard_C : (Finset.univ.filter (· ∈ closedLiftEvent hreg hD o (2 * n))).card =
      Fintype.card (TreeBridgeWalk D n) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e
  have hcard_E : (Finset.univ.filter (· ∈ E)).card = (Finset.univ.filter P).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ by
          have hwE : w ∈ E := (Finset.mem_filter.mp hw).2
          exact ⟨e ⟨w, hwE.choose⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwE.choose_spec⟩⟩
        invFun := fun ⟨tb, htb⟩ ↦ by
          let w := e.symm tb
          refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, ?_⟩⟩
          rw [← he_apply w.1 w.2, e.apply_symm_apply]
          exact (Finset.mem_filter.mp htb).2
        left_inv := fun ⟨w, hw⟩ ↦ by
          dsimp only
          have hwE : w ∈ E := (Finset.mem_filter.mp hw).2
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (e.symm_apply_apply ⟨w, hwE.choose⟩)
        right_inv := fun ⟨tb, _⟩ ↦ Subtype.ext (e.apply_symm_apply tb) }
  change bridgeProb G o (2 * n) E = _
  rw [bridgeProb_def, bridgeProb_def, treeBridgeProb_eq_card_filter_div, hcard_C, hcard_E]
  by_cases hbc : bridgeCount G o (2 * n) = 0
  · simp [hbc]
  · have hbc_ne : (bridgeCount G o (2 * n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbc
    field_simp [hbc_ne, hcard_pos.ne']

/-- Lemma `lem:lifting`, equation `\eqref{eq:liftgeometry}` (part 1): if `G` is not acyclic and the
lift of `w` does not close (`w ∉ closedLiftEvent`), then $\lfloor g_N / 2 \rfloor \le H_m \le m/2$.
-/
theorem bridgeMaxDist_bounds_of_notMem_closedLiftEvent {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) {o : V} {m : ℕ}
    {w : WalkOfLength G o o m} (hacyc : ¬ G.IsAcyclic) (hw : w ∉ closedLiftEvent hreg hD o m) :
    G.girth / 2 ≤ bridgeMaxDist w ∧ bridgeMaxDist w ≤ m / 2 := by
  refine ⟨?_, bridgeMaxDist_le_div_two w⟩
  have hg3 : 3 ≤ G.girth := G.three_le_girth hacyc
  have hR_lt : 2 * treeBallRadius G + 1 < G.girth := by rw [treeBallRadius_def]; omega
  by_contra hlt
  have hle : bridgeMaxDist w ≤ treeBallRadius G := by rw [treeBallRadius_def]; omega
  set q := (liftedWalk hreg hD o w).walk
  have hq_len : q.length = m := (liftedWalk hreg hD o w).length_eq
  have hcov := (isStrongCovering_universalTreeCover hreg hD o).isWeakCovering
  have hind : ∀ j ≤ m, ∀ γ : G.Walk o (w.val.getVert j), γ.length ≤ treeBallRadius G →
      ∀ (y : RegularTreeVertex D) (γ_lift : (regularTreeGraph D).Walk (regularTreeRoot D) y),
        universalTreeCover hreg hD o y = w.val.getVert j → γ_lift.length = γ.length →
        y = q.getVert j := by
    intro j
    induction j with
    | zero =>
      intro _ γ hγ y γ_lift hy hlen
      have h0 : w.val.getVert 0 = o := w.val.getVert_zero
      have hroot : q.getVert 0 = regularTreeRoot D := q.getVert_zero
      rw [hroot]; symm
      exact eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc γ_lift.length γ_lift rfl
        (by omega) ((universalTreeCover_root hreg hD o).trans (hy.trans h0).symm)
    | succ j ih =>
      intro hj γ hγ y γ_lift hy hlen
      have hreach_j : G.Reachable o (w.val.getVert j) := ⟨w.val.take j⟩
      obtain ⟨γ₀, hγ₀_len⟩ := hreach_j.exists_walk_length_eq_dist
      have hγ₀_le : γ₀.length ≤ treeBallRadius G :=
        hγ₀_len.trans_le ((dist_getVert_le_bridgeMaxDist w (by omega)).trans hle)
      obtain ⟨y₀, γ₀_lift, hy₀, hγ₀_lift_len, _⟩ :=
        hcov.exists_walk_lift γ₀ (universalTreeCover_root hreg hD o)
      have hy₀_eq : y₀ = q.getVert j := ih (by omega) γ₀ hγ₀_le y₀ γ₀_lift hy₀ hγ₀_lift_len
      subst hy₀_eq
      have hstep : (regularTreeGraph D).Adj (q.getVert j) (q.getVert (j + 1)) :=
        adj_getVert_succ q (by omega)
      let loop := γ_lift.reverse.append (γ₀_lift.concat hstep)
      have hloop_len : loop.length < G.girth := by
        simp only [loop, Walk.length_append, Walk.length_reverse, Walk.length_concat]
        omega
      refine eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc loop.length loop rfl
        hloop_len ?_
      exact hy.trans (getVert_liftedWalk hreg hD o w (j + 1)).symm
  have hwm : w.val.getVert m = o :=
    (congrArg w.val.getVert w.length_val.symm).trans w.val.getVert_length
  let γm : G.Walk o (w.val.getVert m) := (Walk.nil : G.Walk o o).copy rfl hwm.symm
  have hend : regularTreeRoot D = q.getVert m :=
    hind m le_rfl γm (by simp [γm]) (regularTreeRoot D) .nil
      ((universalTreeCover_root hreg hD o).trans hwm.symm) (by simp [γm])
  have hqm : q.getVert m = (liftedWalk hreg hD o w).endpoint :=
    (congrArg q.getVert hq_len.symm).trans q.getVert_length
  exact hw (mem_closedLiftEvent_iff.mpr (hqm.symm.trans hend.symm))

/-- Projection from `regularTreeGraph D` to `G` never increases maximum distance from the root:
$H_m \le \widetilde{H}_m$. -/
theorem bridgeMaxDist_le_liftedMaxDist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (w : WalkOfLength G o o m) :
    bridgeMaxDist w ≤ liftedMaxDist hreg hD o w := by
  rw [bridgeMaxDist_le_iff]
  intro j hj
  have hcov := (isStrongCovering_universalTreeCover hreg hD o).isWeakCovering
  have hle := hcov.dist_le (connected_regularTreeGraph D (regularTreeRoot D)
    ((liftedWalk hreg hD o w).walk.getVert j))
  rw [universalTreeCover_root, getVert_liftedWalk] at hle
  exact hle.trans (Finset.le_sup (f := fun k ↦ (regularTreeGraph D).dist (regularTreeRoot D)
    ((liftedWalk hreg hD o w).walk.getVert k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Lemma `lem:lifting`, equation `\eqref{eq:liftgeometry}` (part 2): when $\widetilde{H}_m \le R_N$
on a non-acyclic $D$-regular graph, `bridgeMaxDist w = liftedMaxDist hreg hD o w`. -/
theorem bridgeMaxDist_eq_liftedMaxDist_of_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) {o : V} {m : ℕ}
    {w : WalkOfLength G o o m} (hacyc : ¬ G.IsAcyclic)
    (hlift : liftedMaxDist hreg hD o w ≤ treeBallRadius G) :
    bridgeMaxDist w = liftedMaxDist hreg hD o w := by
  apply le_antisymm (bridgeMaxDist_le_liftedMaxDist hreg hD o w)
  have hg3 : 3 ≤ G.girth := G.three_le_girth hacyc
  have hR_lt : 2 * treeBallRadius G < G.girth := by rw [treeBallRadius_def]; omega
  have hcov := (isStrongCovering_universalTreeCover hreg hD o).isWeakCovering
  rw [liftedMaxDist_le_iff]
  intro j hj
  set x := (liftedWalk hreg hD o w).walk.getVert j
  have hπx : universalTreeCover hreg hD o x = w.val.getVert j :=
    getVert_liftedWalk hreg hD o w j
  have hx_dist : (regularTreeGraph D).dist (regularTreeRoot D) x ≤ treeBallRadius G :=
    (liftedMaxDist_le_iff hreg hD o w (treeBallRadius G)).mp hlift j hj
  obtain ⟨p_tree, hp_tree⟩ :=
    (connected_regularTreeGraph D (regularTreeRoot D) x).exists_walk_length_eq_dist
  have hreach : G.Reachable o (w.val.getVert j) := ⟨w.val.take j⟩
  obtain ⟨γ, hγ⟩ := hreach.exists_walk_length_eq_dist
  have hγ_le : γ.length ≤ treeBallRadius G := by
    have h1 := hcov.dist_le (connected_regularTreeGraph D (regularTreeRoot D) x)
    rw [universalTreeCover_root, hπx] at h1
    exact hγ.trans_le (h1.trans hx_dist)
  obtain ⟨y, γ_lift, hy, hγ_lift_len, _⟩ :=
    hcov.exists_walk_lift γ (universalTreeCover_root hreg hD o)
  have hxy : x = y :=
    eq_of_universalTreeCover_eq_of_lt_girth hreg hD o hacyc (p_tree.reverse.append γ_lift).length
      (p_tree.reverse.append γ_lift) rfl
      (by simp only [Walk.length_append, Walk.length_reverse]; omega) (hπx.trans hy.symm)
  subst hxy
  exact ((SimpleGraph.dist_le γ_lift).trans_eq (hγ_lift_len.trans hγ)).trans
    (dist_getVert_le_bridgeMaxDist w hj)

/-- Injective tree-ball cardinality bound (`R-bridges.tex`, lines 644--646): on any finite
non-acyclic $D$-regular graph with $3 \le D$, $(D - 1)^{R_N} \le |V|$. -/
theorem pow_treeBallRadius_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 3 ≤ D)
    (hacyc : ¬ G.IsAcyclic) :
    (D - 1) ^ treeBallRadius G ≤ Fintype.card V := by
  have hg3 : 3 ≤ G.girth := G.three_le_girth hacyc
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hacyc fun v _ _ ↦ hemp.elim v
  have : Nonempty V := hne
  obtain ⟨o⟩ := hne
  rcases eq_or_ne (treeBallRadius G) 0 with hR0 | hR_pos
  · rw [hR0, pow_zero]
    exact Fintype.card_pos
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, treeBallRadius G = r + 1 :=
      Nat.exists_eq_succ_of_ne_zero hR_pos
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, D = k + 1 := ⟨D - 1, by omega⟩
    rw [Nat.add_sub_cancel, hr]
    let embed : (Fin (r + 1) → Fin k) → RegularTreeVertex (k + 1) := fun f ↦
      RegularTreeBranch.branch (f 0).castSucc (List.ofFn fun i : Fin r ↦ f i.succ)
    have hembed_inj : Function.Injective embed := by
      intro f₁ f₂ heq
      obtain ⟨h0, htail⟩ := RegularTreeBranch.branch.inj heq
      have hf0 : f₁ 0 = f₂ 0 := Fin.castSucc_injective k h0
      have hfn : (fun i : Fin r ↦ f₁ i.succ) = (fun i : Fin r ↦ f₂ i.succ) :=
        List.ofFn_injective htail
      funext i
      exact Fin.cases hf0 (fun j ↦ congrFun hfn j) i
    have hembed_dist : ∀ f : Fin (r + 1) → Fin k,
        (regularTreeGraph (k + 1)).dist (regularTreeRoot (k + 1)) (embed f) = r + 1 := by
      intro f
      rw [dist_regularTreeGraph_root, vertexDepth_succ, RegularTreeBranch.depth_branch,
        List.length_ofFn]
    have hcov_inj : Function.Injective (universalTreeCover hreg (by omega) o ∘ embed) := by
      intro f₁ f₂ hπeq
      apply hembed_inj
      obtain ⟨p₁, hp₁⟩ :=
        (connected_regularTreeGraph (k + 1) (regularTreeRoot (k + 1))
          (embed f₁)).exists_walk_length_eq_dist
      obtain ⟨p₂, hp₂⟩ :=
        (connected_regularTreeGraph (k + 1) (regularTreeRoot (k + 1))
          (embed f₂)).exists_walk_length_eq_dist
      have hlen_lt : (p₁.reverse.append p₂).length < G.girth := by
        simp only [Walk.length_append, Walk.length_reverse, hp₁, hp₂, hembed_dist]
        rw [treeBallRadius_def] at hr; omega
      exact eq_of_universalTreeCover_eq_of_lt_girth hreg (by omega) o hacyc
        (p₁.reverse.append p₂).length (p₁.reverse.append p₂) rfl hlen_lt hπeq
    have hcard := Fintype.card_le_of_injective _ hcov_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard

end LiftingLemma

/-! ### 3. Direct Spectral Return Bounds on Ramanujan Graphs -/

section DirectSpectralBounds

/-- Index set of nontrivial sorted normalized adjacency eigenvalues of `G` (excluding index `0`,
and excluding the last index `|V| - 1` when `G` is bipartite). -/
noncomputable def nontrivialEigIndices {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Fin (Fintype.card V)) := by
  classical
  exact Finset.univ.filter fun i : Fin (Fintype.card V) ↦
    0 < i.val ∧ (G.IsBipartite → i.val + 1 < Fintype.card V)

/-- Complement index set of trivial sorted normalized adjacency eigenvalues of `G`. -/
noncomputable def trivialEigIndices {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Fin (Fintype.card V)) := by
  classical exact Finset.univ \ nontrivialEigIndices G

/-- Exact partition of any spectral sum into `trivialEigIndices G` and `nontrivialEigIndices G`. -/
theorem sum_split_eigIndices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : Fin (Fintype.card V) → ℝ) :
    (∑ i : Fin (Fintype.card V), f i) =
      (∑ i ∈ trivialEigIndices G, f i) + ∑ i ∈ nontrivialEigIndices G, f i := by
  classical
  have hsub : nontrivialEigIndices G ⊆ Finset.univ := Finset.subset_univ _
  rw [trivialEigIndices, Finset.sum_sdiff_eq_sub hsub, sub_add_cancel]

private lemma trivialEigIndices_eq_of_not_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 4 ≤ Fintype.card V) (hnbip : ¬ G.IsBipartite) :
    trivialEigIndices G = {⟨0, by omega⟩} := by
  classical
  ext ⟨i, hi⟩
  simp only [trivialEigIndices, nontrivialEigIndices, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_filter, true_and, Finset.mem_singleton, Fin.ext_iff, hnbip, IsEmpty.forall_iff,
    and_true, not_lt, Nat.le_zero]

private lemma trivialEigIndices_eq_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 4 ≤ Fintype.card V) (hbip : G.IsBipartite) :
    trivialEigIndices G = {⟨0, by omega⟩, Fin.rev ⟨0, by omega⟩} := by
  classical
  ext ⟨i, hi⟩
  simp only [trivialEigIndices, nontrivialEigIndices, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_filter, true_and, hbip, forall_const, not_and_or, not_lt, Nat.le_zero,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_rev]
  omega

/-- On any graph with at least $4$ vertices, `trivialEigIndices G` has cardinality at most $2$,
and every index in `trivialEigIndices G` has eigenvalue $\pm 1$ on an `IsRamanujan G D` graph
($3 \le D$). -/
theorem card_trivialEigIndices_le_two_and_abs_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D) (hD : 3 ≤ D) :
    (trivialEigIndices G).card ≤ 2 ∧
      ∀ i ∈ trivialEigIndices G, |G.normAdjEigenvalue i| = 1 := by
  have : Nonempty V := hR.connected.nonempty
  have hcard : 4 ≤ Fintype.card V := hR.four_le_card hD
  have hreg : G.IsRegularOfDegree D := hR.isRegularOfDegree
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; omega
  have hi₀ : G.normAdjEigenvalue ⟨0, Fintype.card_pos⟩ = 1 := G.normAdjEigenvalue_zero_eq_one
  by_cases hbip : G.IsBipartite
  · rw [trivialEigIndices_eq_of_isBipartite hcard hbip]
    refine ⟨Finset.card_le_two, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [hi₀, abs_one]
    · rw [Finset.mem_singleton.mp hi',
        normAdjEigenvalue_rev_eq_neg_of_isBipartite hdeg hbip ⟨0, by omega⟩, hi₀]
      simp
  · rw [trivialEigIndices_eq_of_not_isBipartite hcard hbip]
    refine ⟨by simp, fun i hi ↦ ?_⟩
    rw [Finset.mem_singleton.mp hi, hi₀, abs_one]

/-- Exact expression for $u_N(r) - \sigma_N(r)$ as the normalized sum of $r$-th powers over
`nontrivialEigIndices G`. -/
theorem returnProb_sub_trivialSpectralTerm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D)
    (hvt : G.IsVertexTransitive) (hD : 3 ≤ D) (o : V) (r : ℕ) :
    returnProb G o r - trivialSpectralTerm G r =
      (∑ i ∈ nontrivialEigIndices G, G.normAdjEigenvalue i ^ r) / (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨o⟩
  have hcard : 4 ≤ Fintype.card V := hR.four_le_card hD
  have hreg : G.IsRegularOfDegree D := hR.isRegularOfDegree
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; omega
  rw [returnProb_eq_sum_normAdjEigenvalues_div hvt hdeg o r, sum_split_eigIndices G, add_div]
  have hi₀ : G.normAdjEigenvalue ⟨0, Fintype.card_pos⟩ = 1 := G.normAdjEigenvalue_zero_eq_one
  have htriv : (∑ i ∈ trivialEigIndices G, G.normAdjEigenvalue i ^ r) / (Fintype.card V : ℝ) =
      trivialSpectralTerm G r := by
    by_cases hbip : G.IsBipartite
    · rw [trivialEigIndices_eq_of_isBipartite hcard hbip, trivialSpectralTerm_of_isBipartite hbip]
      have hne : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≠ Fin.rev ⟨0, by omega⟩ := by
        simp [Fin.ext_iff, Fin.val_rev]; omega
      rw [Finset.sum_pair hne, hi₀, one_pow,
        normAdjEigenvalue_rev_eq_neg_of_isBipartite hdeg hbip ⟨0, by omega⟩, hi₀]
    · rw [trivialEigIndices_eq_of_not_isBipartite hcard hbip,
        trivialSpectralTerm_of_not_isBipartite hbip, Finset.sum_singleton, hi₀, one_pow]
  rw [htriv, add_sub_cancel_left]

/-- Every eigenvalue indexed by `nontrivialEigIndices G` on an `IsRamanujan G D` graph lies in
$[-\rho(D), \rho(D)]$. -/
theorem abs_normAdjEigenvalue_le_of_mem_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (hR : IsRamanujan G D)
    {i : Fin (Fintype.card V)} (hi : i ∈ nontrivialEigIndices G) :
    |G.normAdjEigenvalue i| ≤ rho D := by
  classical
  simp only [nontrivialEigIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hR.abs_normAdjEigenvalue_le_of_pos hi.1 hi.2

/-- Two-sided spectral bound $|u_N(r) - \sigma_N(r)| \le \rho^r$ for all step counts $r$ on any
vertex-transitive $D$-regular Ramanujan graph with $3 \le D$. -/
theorem abs_returnProb_sub_trivialSpectralTerm_le_pow {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : ℕ} (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive)
    (hD : 3 ≤ D) (o : V) (r : ℕ) :
    |returnProb G o r - trivialSpectralTerm G r| ≤ rho D ^ r := by
  classical
  have : Nonempty V := ⟨o⟩
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [returnProb_sub_trivialSpectralTerm_eq hR hvt hD o r, abs_div, abs_of_pos hN_pos,
    div_le_iff₀ hN_pos]
  calc
    |∑ i ∈ nontrivialEigIndices G, G.normAdjEigenvalue i ^ r|
        ≤ ∑ i ∈ nontrivialEigIndices G, |G.normAdjEigenvalue i ^ r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ nontrivialEigIndices G, rho D ^ r := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_normAdjEigenvalue_le_of_mem_nontrivial hR hi) r
    _ = ((nontrivialEigIndices G).card : ℝ) * rho D ^ r := by simp
    _ ≤ (Fintype.card V : ℝ) * rho D ^ r := by
        have hle : (nontrivialEigIndices G).card ≤ Fintype.card V := by
          simpa using Finset.card_le_univ (nontrivialEigIndices G)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg (rho_pos hD).le r)
    _ = rho D ^ r * (Fintype.card V : ℝ) := mul_comm _ _

/-- At even times $m$, positivity of even powers of nontrivial eigenvalues gives $s_N \le u_N(m)$.
-/
theorem stationaryWeight_le_returnProb_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive) (hD : 3 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) :
    stationaryWeight G ≤ returnProb G o m := by
  classical
  rw [← trivialSpectralTerm_eq_stationaryWeight_of_even G hm, ← sub_nonneg,
    returnProb_sub_trivialSpectralTerm_eq hR hvt hD o m]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hm.pow_nonneg _) (Nat.cast_nonneg _)

/-- At even times $m$, $u_N(m) - s_N \le \rho^m$. -/
theorem returnProb_sub_stationaryWeight_le_of_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive) (hD : 3 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) :
    returnProb G o m - stationaryWeight G ≤ rho D ^ m := by
  rw [← trivialSpectralTerm_eq_stationaryWeight_of_even G hm]
  exact (le_abs_self _).trans (abs_returnProb_sub_trivialSpectralTerm_le_pow hR hvt hD o m)

/-- For every step count $r \in \mathbb{N}$, $u_N(r) \le s_N + \rho^r$. -/
theorem returnProb_le_stationaryWeight_add_pow {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : ℕ} (hR : IsRamanujan G D) (hvt : G.IsVertexTransitive) (hD : 3 ≤ D) (o : V) (r : ℕ) :
    returnProb G o r ≤ stationaryWeight G + rho D ^ r := by
  have h1 := (le_abs_self _).trans (abs_returnProb_sub_trivialSpectralTerm_le_pow hR hvt hD o r)
  have h2 := trivialSpectralTerm_le_stationaryWeight G r
  linarith

end DirectSpectralBounds

end Papers.arxiv_2609_35213
