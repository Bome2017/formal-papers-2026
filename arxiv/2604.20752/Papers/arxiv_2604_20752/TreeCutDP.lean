module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20752.CutSubgraphs

/-!
# Semantic Tree Dynamic Programming for Majority C-Coloring

This module formalizes the semantic postorder dynamic-programming quantities $f(x)$, $g(x)$,
$h(x) = g(x) - f(x) + 1$, and root optimum $s = \overline{\chi}_{\geqslant}(T)$ on a rooted
tree $(T, r)$, together with their exact recurrence identities and $\{0, 1\}$-margin theorems
from Section 5.2 (`sec:tree`, lines 1007–1046) of Csilla Bujtás, Magda Dettlaff, Hanna
Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"* (`arXiv:2604.20752`).

## Main declarations

- `IsSubtreeFCut`, `IsSubtreeGCut`, `IsSubtreeBoundedCut`:
  rooted subtree cut conditions matching the capacity constraints $\lfloor \deg_T(x)/2 \rfloor$
  and $\lfloor \deg_T(x)/2 \rfloor - 1$ at $x$, and $\lfloor \deg_T(z)/2 \rfloor$ at all
  descendants $z \ne x$.
- `treeCutF`, `treeCutG`, `treeCutH`, `treeCutRoot`:
  semantic DP values on a finite rooted tree $(T, r)$.
- `treeCutRoot_eq_majorityCChromaticNum`, `treeCutG_le_treeCutF`,
  `treeCutF_le_treeCutG_add_one`, `treeCutH_eq_zero_or_one`:
  root equality $\mathrm{treeCutRoot}(T, r) = \overline{\chi}_{\geqslant}(T)$ and
  $h(x) \in \{0, 1\}$.
- `treeCutF_eq_dp`, `treeCutG_eq_dp`, `treeCut_eq_of_le_sub_one`, `treeCut_eq_of_ge`,
  `treeCutRoot_eq_dp`:
  exact DP recurrences for both $d \le c - 1$ and $d \ge c$ and root cutoff
  $c' = \min(d, \lfloor \deg_T(r)/2 \rfloor)$ (including $d < \lfloor \deg_T(r)/2 \rfloor$).

## Source correspondence

Corresponds to Section 5.2 (`sec:tree`, lines 1007–1046) of `arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

section TreeDPSemantic

variable {V : Type*}

/-- A cut subgraph `F` of the rooted subtree `T(x)` valid for the `f(x)` dynamic-programming
state: every vertex `z` in `T(x)` has cut-degree at most `T.degree z / 2`, and `x` has cut-degree
in `T(x)` at most `(T(x).degree x + 1) / 2`. -/
def IsSubtreeFCut [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (F : Set (Sym2 (hT.sector r x))) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ hT.sector r x)
  let _ := Classical.decRel T.Adj
  let _ := Classical.decPred (· ∈ F)
  let Tx := T.induce (hT.sector r x)
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  F ⊆ Tx.edgeSet ∧
    (∀ z : hT.sector r x, 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
    2 * (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ ≤
      Tx.degree ⟨x, hT.self_mem_sector r x⟩ + 1

/-- Definitional expansion of `IsSubtreeFCut`. -/
theorem isSubtreeFCut_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeFCut T hT r x F =
      (let _ := Classical.decEq V
      let _ := Classical.decPred (· ∈ hT.sector r x)
      let _ := Classical.decRel T.Adj
      let _ := Classical.decPred (· ∈ F)
      let Tx := T.induce (hT.sector r x)
      let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x, 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
        2 * (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ ≤
          Tx.degree ⟨x, hT.self_mem_sector r x⟩ + 1) :=
  rfl

/-- A cut subgraph `F` of the rooted subtree `T(x)` valid for the `g(x)` dynamic-programming
state: every vertex `z` in `T(x)` has cut-degree at most `T.degree z / 2`, and `x` has cut-degree
in `T(x)` at most `(T(x).degree x - 1) / 2` (equivalently `2 * d + 1 ≤ T(x).degree x`). -/
def IsSubtreeGCut [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (F : Set (Sym2 (hT.sector r x))) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ hT.sector r x)
  let _ := Classical.decRel T.Adj
  let _ := Classical.decPred (· ∈ F)
  let Tx := T.induce (hT.sector r x)
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  F ⊆ Tx.edgeSet ∧
    (∀ z : hT.sector r x, 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
    2 * (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ + 1 ≤
      Tx.degree ⟨x, hT.self_mem_sector r x⟩

/-- Definitional expansion of `IsSubtreeGCut`. -/
theorem isSubtreeGCut_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeGCut T hT r x F =
      (let _ := Classical.decEq V
      let _ := Classical.decPred (· ∈ hT.sector r x)
      let _ := Classical.decRel T.Adj
      let _ := Classical.decPred (· ∈ F)
      let Tx := T.induce (hT.sector r x)
      let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x, 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
        2 * (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ + 1 ≤
          Tx.degree ⟨x, hT.self_mem_sector r x⟩) :=
  rfl

/-- Capacity-bounded cut condition on the rooted subtree `T(x)`: every vertex `z ≠ x` has
cut-degree at most `T.degree z / 2`, while the subtree root `x` has cut-degree at most `cap`. -/
def IsSubtreeBoundedCut [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (cap : ℕ) (F : Set (Sym2 (hT.sector r x))) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decPred (· ∈ hT.sector r x)
  let _ := Classical.decRel T.Adj
  let _ := Classical.decPred (· ∈ F)
  let Tx := T.induce (hT.sector r x)
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  F ⊆ Tx.edgeSet ∧
    (∀ z : hT.sector r x, z.1 ≠ x → 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
    (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ ≤ cap

/-- Definitional expansion of `IsSubtreeBoundedCut`. -/
theorem isSubtreeBoundedCut_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V)
    (cap : ℕ) (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeBoundedCut T hT r x cap F =
      (let _ := Classical.decEq V
      let _ := Classical.decPred (· ∈ hT.sector r x)
      let _ := Classical.decRel T.Adj
      let _ := Classical.decPred (· ∈ F)
      let Tx := T.induce (hT.sector r x)
      let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x, z.1 ≠ x → 2 * (Tx.deleteEdges Fᶜ).degree z ≤ T.degree z.1) ∧
        (Tx.deleteEdges Fᶜ).degree ⟨x, hT.self_mem_sector r x⟩ ≤ cap) :=
  rfl

/-- The semantic DP value `f(x)` on a rooted tree `(T, r)`: the maximum number of connected
components obtainable from `T(x)` by deleting an `IsSubtreeFCut`. -/
noncomputable def treeCutF [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) : ℕ :=
  sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeFCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}

/-- Definitional expansion of `treeCutF`. -/
theorem treeCutF_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) :
    treeCutF T hT r x = sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
      IsSubtreeFCut T hT r x F ∧
        k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent} :=
  rfl

/-- The semantic DP value `g(x)` on a rooted tree `(T, r)`: the maximum number of connected
components obtainable from `T(x)` by deleting an `IsSubtreeGCut`. -/
noncomputable def treeCutG [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) : ℕ :=
  sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeGCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}

/-- Definitional expansion of `treeCutG`. -/
theorem treeCutG_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) :
    treeCutG T hT r x = sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
      IsSubtreeGCut T hT r x F ∧
        k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent} :=
  rfl

/-- The semantic DP margin `h(x) = g(x) - f(x) + 1` (written in `ℕ` as `g(x) + 1 - f(x)`). -/
noncomputable def treeCutH [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) : ℕ :=
  treeCutG T hT r x + 1 - treeCutF T hT r x

/-- Definitional expansion of `treeCutH`. -/
theorem treeCutH_def [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (r x : V) :
    treeCutH T hT r x = treeCutG T hT r x + 1 - treeCutF T hT r x :=
  rfl

/-- The semantic root optimum `s` on `(T, r)`: the largest number of connected components
obtainable from `T(r)` by a cut with root capacity `T.degree r / 2`. -/
noncomputable def treeCutRoot [Fintype V] (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (r : V) : ℕ :=
  sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r r)),
    IsSubtreeBoundedCut T hT r r (T.degree r / 2) F ∧
      k = Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent}

/-- Definitional expansion of `treeCutRoot`. -/
theorem treeCutRoot_def [Fintype V] (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    treeCutRoot T hT r = sSup {k : ℕ | ∃ F : Set (Sym2 (hT.sector r r)),
      IsSubtreeBoundedCut T hT r r (T.degree r / 2) F ∧
        k = Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent} :=
  rfl

/-- Equivalence between the root sector `hT.sector r r` and `V`. -/
def rootSectorEquiv {T : SimpleGraph V} (hT : T.IsTree) (r : V) : hT.sector r r ≃ V where
  toFun := Subtype.val
  invFun v := ⟨v, hT.isAncestor_root r v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem rootSectorEquiv_apply {T : SimpleGraph V} (hT : T.IsTree) (r : V) (v : hT.sector r r) :
    rootSectorEquiv hT r v = v.1 :=
  rfl

@[simp, grind =]
theorem rootSectorEquiv_symm_apply {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    ((rootSectorEquiv hT r).symm v : V) = v :=
  rfl

private lemma isSubtreeFCut_iff_ncard [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r x : V) (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeFCut T hT r x F ↔
      let Tx := T.induce (hT.sector r x)
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x,
          2 * ((Tx.deleteEdges Fᶜ).neighborSet z).ncard ≤ (T.neighborSet z.1).ncard) ∧
        2 * ((Tx.deleteEdges Fᶜ).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard ≤
          (Tx.neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard + 1 := by
  simp only [IsSubtreeFCut]
  simp_rw [← SimpleGraph.ncard_neighborSet]

private lemma isSubtreeGCut_iff_ncard [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r x : V) (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeGCut T hT r x F ↔
      let Tx := T.induce (hT.sector r x)
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x,
          2 * ((Tx.deleteEdges Fᶜ).neighborSet z).ncard ≤ (T.neighborSet z.1).ncard) ∧
        2 * ((Tx.deleteEdges Fᶜ).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard + 1 ≤
          (Tx.neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard := by
  simp only [IsSubtreeGCut]
  simp_rw [← SimpleGraph.ncard_neighborSet]

/-- `Set.ncard` characterization of `IsSubtreeBoundedCut`. -/
theorem isSubtreeBoundedCut_iff_ncard [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r x : V) (cap : ℕ) (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeBoundedCut T hT r x cap F ↔
      let Tx := T.induce (hT.sector r x)
      F ⊆ Tx.edgeSet ∧
        (∀ z : hT.sector r x, z.1 ≠ x →
          2 * ((Tx.deleteEdges Fᶜ).neighborSet z).ncard ≤ (T.neighborSet z.1).ncard) ∧
        ((Tx.deleteEdges Fᶜ).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard ≤ cap := by
  simp only [IsSubtreeBoundedCut]
  simp_rw [← SimpleGraph.ncard_neighborSet]

private lemma isSubtreeFCut_iff_boundedCut [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {r x : V} (hxr : x ≠ r)
    (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeFCut T hT r x F ↔ IsSubtreeBoundedCut T hT r x (T.degree x / 2) F := by
  classical
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  have hT_deg : (T.neighborSet x).ncard = T.degree x := SimpleGraph.ncard_neighborSet T x
  have hdeg_eq : ((T.induce (hT.sector r x)).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard + 1 =
      T.degree x := by
    rw [SimpleGraph.ncard_neighborSet, degree_induce_sector_self hT r x,
      card_childrenFinset_ne hT hxr]
  rw [isSubtreeFCut_iff_ncard, isSubtreeBoundedCut_iff_ncard]
  dsimp only
  constructor
  · rintro ⟨hsub, hall, _⟩
    refine ⟨hsub, fun z _ ↦ hall z, ?_⟩
    have h1 := hall ⟨x, hT.self_mem_sector r x⟩
    dsimp only at h1
    omega
  · rintro ⟨hsub, hne, hcap⟩
    refine ⟨hsub, fun z ↦ ?_, by omega⟩
    by_cases hz : z.1 = x
    · have hz' : z = ⟨x, hT.self_mem_sector r x⟩ := Subtype.ext hz
      subst hz'
      dsimp only
      omega
    · exact hne z hz

private lemma isSubtreeGCut_iff_boundedCut [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {r x : V} (hxr : x ≠ r)
    (hnl : 1 < T.degree x) (F : Set (Sym2 (hT.sector r x))) :
    IsSubtreeGCut T hT r x F ↔ IsSubtreeBoundedCut T hT r x (T.degree x / 2 - 1) F := by
  classical
  let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
  have hT_deg : (T.neighborSet x).ncard = T.degree x := SimpleGraph.ncard_neighborSet T x
  have hdeg_eq : ((T.induce (hT.sector r x)).neighborSet ⟨x, hT.self_mem_sector r x⟩).ncard + 1 =
      T.degree x := by
    rw [SimpleGraph.ncard_neighborSet, degree_induce_sector_self hT r x,
      card_childrenFinset_ne hT hxr]
  rw [isSubtreeGCut_iff_ncard, isSubtreeBoundedCut_iff_ncard]
  dsimp only
  constructor
  · rintro ⟨hsub, hall, hx⟩
    exact ⟨hsub, fun z _ ↦ hall z, by omega⟩
  · rintro ⟨hsub, hne, hcap⟩
    refine ⟨hsub, fun z ↦ ?_, by omega⟩
    by_cases hz : z.1 = x
    · have hz' : z = ⟨x, hT.self_mem_sector r x⟩ := Subtype.ext hz
      subst hz'
      dsimp only
      omega
    · exact hne z hz

/-- Assembling capacity-bounded cuts on non-leaf children (and empty cuts on leaf children)
together with cut edges to a subset `I` of capacity at most `cap` yields a valid
`IsSubtreeBoundedCut T hT r x cap` on `T(x)`. -/
theorem isSubtreeBoundedCut_assemble [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} {cap : ℕ} {I : Finset V}
    (hI_sub : I ⊆ nonLeafChildrenFinset T hT r x) (hI_cap : I.card ≤ cap)
    (Fc : ∀ c : V, hT.IsChild r x c → Set (Sym2 (hT.sector r c)))
    [DecidablePred (· ∈ nonLeafChildrenFinset T hT r x)] [DecidablePred (· ∈ I)]
    (hFc_cut : ∀ c (hc : hT.IsChild r x c),
      if c ∈ nonLeafChildrenFinset T hT r x then
        IsSubtreeBoundedCut T hT r c (if c ∈ I then T.degree c / 2 - 1 else T.degree c / 2)
          (Fc c hc)
      else Fc c hc = ∅) :
    IsSubtreeBoundedCut T hT r x cap (assembleSectorEdges I Fc) := by
  classical
  let Tx := T.induce (hT.sector r x)
  let F := assembleSectorEdges I Fc
  have hFc_edge : ∀ c (hc : hT.IsChild r x c), Fc c hc ⊆ (T.induce (hT.sector r c)).edgeSet := by
    intro c hc
    have h := hFc_cut c hc
    by_cases hnl : c ∈ nonLeafChildrenFinset T hT r x
    · simp only [eq_true hnl, ite_true] at h
      exact (isSubtreeBoundedCut_iff_ncard hT r c _ _).mp h |>.1
    · simp only [eq_false hnl, ite_false] at h
      simp [h]
  rw [isSubtreeBoundedCut_iff_ncard]
  refine ⟨assembleSectorEdges_subset Fc hFc_edge, ?_, ?_⟩
  · intro z hzx
    obtain ⟨c, ⟨hc, hzc⟩, -⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := z.1)).mp ⟨z.2, hzx⟩
    have hz_eq : z = sectorEmb hc ⟨z.1, hzc⟩ := Subtype.ext rfl
    rw [hz_eq]
    by_cases hzc_eq : z.1 = c
    · have hzc_eq' : (sectorEmb hc ⟨z.1, hzc⟩) = ⟨c, hc.isAncestor⟩ := Subtype.ext hzc_eq
      change 2 * ((Tx.deleteEdges Fᶜ).neighborSet (sectorEmb hc ⟨z.1, hzc⟩)).ncard ≤
        (T.neighborSet z.1).ncard
      rw [hzc_eq', ncard_deleteEdges_compl_sector_root hT hc F,
        restrictSectorEdges_assembleSectorEdges Fc hc, mem_assembleSectorEdges_top Fc hc, hzc_eq]
      have hc_deg : (T.neighborSet c).ncard = T.degree c := SimpleGraph.ncard_neighborSet T c
      have hnl := hFc_cut c hc
      by_cases hcnl : c ∈ nonLeafChildrenFinset T hT r x
      · simp only [eq_true hcnl, ite_true] at hnl
        have hdeg_c := (mem_nonLeafChildrenFinset_iff.mp hcnl).2
        by_cases hcI : c ∈ I
        · simp only [eq_true hcI, ite_true] at hnl ⊢
          have hbd := ((isSubtreeBoundedCut_iff_ncard hT r c _ _).mp hnl).2.2
          omega
        · simp only [eq_false hcI, ite_false] at hnl ⊢
          have hbd := ((isSubtreeBoundedCut_iff_ncard hT r c _ _).mp hnl).2.2
          omega
      · have hcI : c ∉ I := fun hm ↦ hcnl (hI_sub hm)
        simp only [eq_false hcnl, ite_false] at hnl
        simp only [eq_false hcI, ite_false]
        have hc_mem : c ∈ hT.childrenFinset r x := (hT.mem_childrenFinset_iff).mpr hc
        have hleaf := leafChild_degree_eq_one hc_mem hcnl
        have hdeg : ((T.induce (hT.sector r c)).deleteEdges (∅ᶜ : Set _)).neighborSet
            ⟨c, hT.self_mem_sector r c⟩ = ∅ := by ext w; simp
        rw [hnl, hdeg, Set.ncard_empty]
        omega
    · rw [ncard_deleteEdges_compl_sector_ne hT hc F hzc_eq,
        restrictSectorEdges_assembleSectorEdges Fc hc]
      have hnl := hFc_cut c hc
      by_cases hcnl : c ∈ nonLeafChildrenFinset T hT r x
      · simp only [eq_true hcnl, ite_true] at hnl
        exact ((isSubtreeBoundedCut_iff_ncard hT r c _ _).mp hnl).2.1 ⟨z.1, hzc⟩ hzc_eq
      · simp only [eq_false hcnl, ite_false] at hnl
        have hc_mem : c ∈ hT.childrenFinset r x := (hT.mem_childrenFinset_iff).mpr hc
        have hleaf := leafChild_degree_eq_one hc_mem hcnl
        exfalso
        have hchild_c : (hT.childrenFinset r c).card = 0 := by
          have := card_childrenFinset_ne hT hc.ne_root; omega
        have hsec : hT.sector r c = {c} := by
          rw [hT.sector_eq_insert_biUnion_children]
          ext w
          simp only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, exists_prop,
            Set.mem_singleton_iff, or_iff_left_iff_imp]
          rintro ⟨d, hd, _⟩
          have hd_mem : d ∈ hT.childrenFinset r c := (hT.mem_childrenFinset_iff).mpr hd
          rw [Finset.card_eq_zero.mp hchild_c] at hd_mem
          exact (Finset.notMem_empty _ hd_mem).elim
        have hzin : z.1 ∈ hT.sector r c := hzc
        rw [hsec, Set.mem_singleton_iff] at hzin
        exact hzc_eq hzin
  · rw [ncard_deleteEdges_compl_self hT r x F]
    have hcard_eq : #{c ∈ (hT.childrenFinset r x).attach |
        s(⟨x, hT.self_mem_sector r x⟩,
          ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F} = I.card := by
      refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
      · intro c hc
        have hmem := (Finset.mem_filter.mp hc).2
        rwa [mem_assembleSectorEdges_top Fc ((hT.mem_childrenFinset_iff).mp c.2)] at hmem
      · intro a b _ _ hab
        exact Subtype.ext hab
      · intro c hcI
        have hc_mem : c ∈ hT.childrenFinset r x :=
          nonLeafChildrenFinset_subset_childrenFinset hT r x (hI_sub hcI)
        refine ⟨⟨c, hc_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
        exact (mem_assembleSectorEdges_top Fc ((hT.mem_childrenFinset_iff).mp hc_mem)).mpr hcI
    rw [hcard_eq]
    exact hI_cap

private lemma restrictSectorEdges_edge_subset {T : SimpleGraph V} {hT : T.IsTree} {r x c : V}
    (hc : hT.IsChild r x c) {F : Set (Sym2 (hT.sector r x))}
    (hF : F ⊆ (T.induce (hT.sector r x)).edgeSet) :
    restrictSectorEdges hc F ⊆ (T.induce (hT.sector r c)).edgeSet := by
  intro e he
  rcases e with ⟨u, v⟩
  exact hF ((mem_restrictSectorEdges_iff hc F s(u, v)).mp he)

private lemma isSubtreeBoundedCut_restrict [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r v : V} {cap : ℕ} {F : Set (Sym2 (hT.sector r v))}
    (hF : IsSubtreeBoundedCut T hT r v cap F) {c : V} (hc : hT.IsChild r v c) :
    (c ∉ nonLeafChildrenFinset T hT r v →
      s(⟨v, hT.self_mem_sector r v⟩, ⟨c, hc.isAncestor⟩) ∉ F) ∧
    (c ∈ nonLeafChildrenFinset T hT r v →
      let Fc := restrictSectorEdges hc F
      let _ := Classical.propDecidable
      if s(⟨v, hT.self_mem_sector r v⟩, ⟨c, hc.isAncestor⟩) ∈ F then
        IsSubtreeGCut T hT r c Fc
      else
        IsSubtreeFCut T hT r c Fc) := by
  classical
  let Fc := restrictSectorEdges hc F
  rw [isSubtreeBoundedCut_iff_ncard] at hF
  obtain ⟨hF_sub, hF_ne, _⟩ := hF
  have hFc_sub := restrictSectorEdges_edge_subset hc hF_sub
  have hzc_ne : (⟨c, hc.isAncestor⟩ : hT.sector r v).1 ≠ v := by
    intro h
    exact hT.notMem_sector_of_isChild hc (h ▸ hT.self_mem_sector r v)
  have hc_deg : (T.neighborSet c).ncard = T.degree c := SimpleGraph.ncard_neighborSet T c
  have hroot := hF_ne ⟨c, hc.isAncestor⟩ hzc_ne
  dsimp only at hroot
  rw [ncard_deleteEdges_compl_sector_root hT hc F] at hroot
  constructor
  · intro hnot hmem
    have hc_mem : c ∈ hT.childrenFinset r v := (hT.mem_childrenFinset_iff).mpr hc
    have hleaf := leafChild_degree_eq_one hc_mem hnot
    simp only [eq_true hmem, ite_true] at hroot
    omega
  · intro hnl
    have hdeg_c := (mem_nonLeafChildrenFinset_iff.mp hnl).2
    have hne_z : ∀ z : hT.sector r c, z.1 ≠ c →
        2 * (((T.induce (hT.sector r c)).deleteEdges Fcᶜ).neighborSet z).ncard ≤
          (T.neighborSet z.1).ncard := by
      intro z hz
      rw [← ncard_deleteEdges_compl_sector_ne hT hc F hz]
      exact hF_ne (sectorEmb hc z) fun h ↦
        hT.notMem_sector_of_isChild hc (h ▸ z.2)
    by_cases hmem : s(⟨v, hT.self_mem_sector r v⟩, ⟨c, hc.isAncestor⟩) ∈ F
    · simp only [eq_true hmem, ite_true] at hroot ⊢
      rw [isSubtreeGCut_iff_boundedCut hT hc.ne_root hdeg_c, isSubtreeBoundedCut_iff_ncard]
      exact ⟨hFc_sub, hne_z, by omega⟩
    · simp only [eq_false hmem, ite_false] at hroot ⊢
      rw [isSubtreeFCut_iff_boundedCut hT hc.ne_root, isSubtreeBoundedCut_iff_ncard]
      exact ⟨hFc_sub, hne_z, by omega⟩

private lemma exists_treeCutF_witness [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) :
    ∃ F : Set (Sym2 (hT.sector r x)), IsSubtreeFCut T hT r x F ∧
      Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent =
        treeCutF T hT r x := by
  let S := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeFCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  have hne : S.Nonempty := by
    refine ⟨_, ∅, ?_, rfl⟩
    rw [isSubtreeFCut_iff_ncard]
    refine ⟨Set.empty_subset _, fun z ↦ ?_, by simp⟩
    have hdeg : (((T.induce (hT.sector r x)).deleteEdges (∅ᶜ : Set _)).neighborSet z) = ∅ := by
      ext w
      simp
    rw [hdeg, Set.ncard_empty]
    omega
  have hbdd : BddAbove S := by
    obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r x
    exact ⟨M, fun k ⟨F, _, hk⟩ ↦ hM ⟨F, hk⟩⟩
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨F, hF, hcard.symm⟩

private lemma exists_treeCutG_witness [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hx : 1 ≤ (hT.childrenFinset r x).card) :
    ∃ F : Set (Sym2 (hT.sector r x)), IsSubtreeGCut T hT r x F ∧
      Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent =
        treeCutG T hT r x := by
  classical
  let S := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeGCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  have hne : S.Nonempty := by
    refine ⟨_, ∅, ?_, rfl⟩
    rw [isSubtreeGCut_iff_ncard]
    refine ⟨Set.empty_subset _, fun z ↦ ?_, ?_⟩
    · have hdeg : (((T.induce (hT.sector r x)).deleteEdges (∅ᶜ : Set _)).neighborSet z) = ∅ := by
        ext w
        simp
      rw [hdeg, Set.ncard_empty]
      omega
    · have hdeg : (((T.induce (hT.sector r x)).deleteEdges (∅ᶜ : Set _)).neighborSet
          ⟨x, hT.self_mem_sector r x⟩) = ∅ := by
        ext w
        simp
      let _ : Fintype (hT.sector r x) := Fintype.ofFinite _
      let _ : (T.induce (hT.sector r x)).LocallyFinite := fun _ ↦ inferInstance
      rw [hdeg, Set.ncard_empty, SimpleGraph.ncard_neighborSet, degree_induce_sector_self hT r x]
      omega
  have hbdd : BddAbove S := by
    obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r x
    exact ⟨M, fun k ⟨F, _, hk⟩ ↦ hM ⟨F, hk⟩⟩
  obtain ⟨F, hF, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨F, hF, hcard.symm⟩

/-- Every vertex `x` satisfies `1 ≤ treeCutF T hT r x`. -/
theorem treeCutF_ge_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) : 1 ≤ treeCutF T hT r x := by
  obtain ⟨F, _, hcard⟩ := exists_treeCutF_witness hT r x
  rw [← hcard]
  have _ : Nonempty (hT.sector r x) := ⟨⟨x, hT.self_mem_sector r x⟩⟩
  exact Nat.card_pos

/-- Every vertex `x` with at least one child satisfies `1 ≤ treeCutG T hT r x`. -/
theorem treeCutG_ge_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hx : 1 ≤ (hT.childrenFinset r x).card) :
    1 ≤ treeCutG T hT r x := by
  obtain ⟨F, _, hcard⟩ := exists_treeCutG_witness hT hx
  rw [← hcard]
  have _ : Nonempty (hT.sector r x) := ⟨⟨x, hT.self_mem_sector r x⟩⟩
  exact Nat.card_pos

private lemma sum_nonLeaf_children_split {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V) {I : Finset V}
    (hI_sub : I ⊆ nonLeafChildrenFinset T hT r x) (f g : V → ℕ)
    [DecidablePred (· ∈ nonLeafChildrenFinset T hT r x)] [DecidablePred (· ∈ I)] :
    (∑ c ∈ hT.childrenFinset r x,
      if c ∈ nonLeafChildrenFinset T hT r x then f c + (if c ∈ I then g c else 0) else 0) =
    ∑ c ∈ nonLeafChildrenFinset T hT r x, f c + ∑ c ∈ I, g c := by
  let NL := nonLeafChildrenFinset T hT r x
  have hNL_sub : NL ⊆ hT.childrenFinset r x := nonLeafChildrenFinset_subset_childrenFinset hT r x
  rw [← Finset.sum_filter (p := fun c ↦ c ∈ NL)]
  have hfilt : (hT.childrenFinset r x).filter (· ∈ NL) = NL := by
    ext c
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hc ↦ hNL_sub hc
  have hI_filt : NL.filter (· ∈ I) = I := by
    ext c
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hc ↦ hI_sub hc
  rw [hfilt, Finset.sum_add_distrib, ← Finset.sum_filter (p := fun c ↦ c ∈ I), hI_filt]

private lemma dp_target_identity [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (cap : ℕ)
    (hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1)
    {L : List V} (hnd : L.Nodup) (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x) :
    let m := min L.length cap
    1 + ((L.take m).map (treeCutG T hT r)).sum +
        ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum =
      1 + ∑ c ∈ nonLeafChildrenFinset T hT r x, (treeCutF T hT r c - 1) +
        ((L.take m).map (treeCutH T hT r)).sum := by
  classical
  dsimp only
  let m := min L.length cap
  let NL := nonLeafChildrenFinset T hT r x
  have hsum_all_F : (∑ c ∈ NL, (treeCutF T hT r c - 1)) =
      ((L.take m).map (fun y ↦ treeCutF T hT r y - 1)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
    have h1 : ∑ c ∈ NL, (treeCutF T hT r c - 1) =
        (L.map (fun y ↦ treeCutF T hT r y - 1)).sum := by
      have hNL_eq : NL = L.toFinset := by
        ext y
        rw [List.mem_toFinset, hmem]
      rw [hNL_eq, ← List.sum_toFinset _ hnd]
    rw [h1]
    conv_lhs => rw [← List.take_append_drop m L, List.map_append, List.sum_append]
  have hGH_eq : ∀ {c : V}, c ∈ NL →
      treeCutG T hT r c = (treeCutF T hT r c - 1) + treeCutH T hT r c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hchild_ih c hc
    dsimp [treeCutH]
    omega
  have htake_sum : ((L.take m).map (treeCutG T hT r)).sum =
      ((L.take m).map (fun y ↦ treeCutF T hT r y - 1)).sum +
      ((L.take m).map (treeCutH T hT r)).sum := by
    have hmap : (L.take m).map (treeCutG T hT r) =
        (L.take m).map (fun y ↦ (treeCutF T hT r y - 1) + treeCutH T hT r y) := by
      refine List.map_congr_left fun y hy ↦ ?_
      exact hGH_eq ((hmem y).mp (List.mem_of_mem_take hy))
    rw [hmap, List.sum_map_add]
  dsimp only [m, NL] at hsum_all_F htake_sum
  omega

/-- Component-count formula when assembling optimal (or target-achieving) child sector cuts over
the prefix `I = (L.take (min L.length cap)).toFinset`. -/
theorem card_components_assemble_dp [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {r x : V} (cap : ℕ)
    (hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1)
    {L : List V} (hnd : L.Nodup) (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (Fc : ∀ c : V, hT.IsChild r x c → Set (Sym2 (hT.sector r c)))
    (hFc_card : ∀ c (hc : hT.IsChild r x c),
      c ∈ nonLeafChildrenFinset T hT r x →
        Nat.card ((T.induce (hT.sector r c)).deleteEdges (Fc c hc)).ConnectedComponent =
          if c ∈ (L.take (min L.length cap)).toFinset then treeCutG T hT r c
          else treeCutF T hT r c) :
    let m := min L.length cap
    Nat.card ((T.induce (hT.sector r x)).deleteEdges
        (assembleSectorEdges (L.take m).toFinset Fc)).ConnectedComponent =
      1 + ((L.take m).map (treeCutG T hT r)).sum +
        ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  classical
  dsimp only
  let m := min L.length cap
  let NL := nonLeafChildrenFinset T hT r x
  let I := (L.take m).toFinset
  have htake_nd : (L.take m).Nodup := hnd.sublist (List.take_sublist m L)
  have hI_sub : I ⊆ NL := fun c hc ↦ (hmem c).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
  have htarget_eq := dp_target_identity hT cap hchild_ih hnd hmem
  dsimp only at htarget_eq
  have hGH_eq : ∀ {c : V}, c ∈ NL →
      treeCutG T hT r c = (treeCutF T hT r c - 1) + treeCutH T hT r c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hchild_ih c hc
    dsimp [treeCutH]
    omega
  let F := assembleSectorEdges I Fc
  rw [deleteEdges_sector_ncard_components hT r x F]
  have hterm_eq : ∀ c : hT.childrenFinset r x,
      (let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
       let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
       if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
         Nat.card Gc.ConnectedComponent
       else
         Nat.card Gc.ConnectedComponent - 1) =
      if c.1 ∈ NL then
        (treeCutF T hT r c.1 - 1) + (if c.1 ∈ I then treeCutH T hT r c.1 else 0)
      else 0 := by
    intro c
    dsimp only
    let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
    rw [restrictSectorEdges_assembleSectorEdges Fc hc, mem_assembleSectorEdges_top Fc hc]
    by_cases hcnl : c.1 ∈ NL
    · have hspec := hFc_card c.1 hc hcnl
      by_cases hcI : c.1 ∈ I
      · have hcI' : c.1 ∈ (L.take (min L.length cap)).toFinset := hcI
        simp only [eq_true hcI', ite_true] at hspec
        simp only [eq_true hcnl, eq_true hcI, ite_true, hspec, hGH_eq hcnl]
      · have hcI' : c.1 ∉ (L.take (min L.length cap)).toFinset := hcI
        simp only [eq_false hcI', ite_false] at hspec
        simp only [eq_true hcnl, eq_false hcI, ite_true, ite_false, hspec, Nat.add_zero]
    · have hcI : c.1 ∉ I := fun h ↦ hcnl (hI_sub h)
      simp only [eq_false hcnl, eq_false hcI, ite_false, card_leaf_sector_components hT hc hcnl _]
  have hsum_eq :
      (∑ c : hT.childrenFinset r x,
        let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
        let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
        if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
          Nat.card Gc.ConnectedComponent
        else
          Nat.card Gc.ConnectedComponent - 1) =
      ∑ c ∈ NL, (treeCutF T hT r c - 1) + ∑ c ∈ I, treeCutH T hT r c := by
    calc _ = ∑ c : hT.childrenFinset r x,
          if c.1 ∈ NL then
            (treeCutF T hT r c.1 - 1) + (if c.1 ∈ I then treeCutH T hT r c.1 else 0)
          else 0 := Finset.sum_congr rfl fun c _ ↦ hterm_eq c
      _ = ∑ c ∈ hT.childrenFinset r x,
          if c ∈ NL then
            (treeCutF T hT r c - 1) + (if c ∈ I then treeCutH T hT r c else 0)
          else 0 := by rw [← Finset.sum_coe_sort (hT.childrenFinset r x)]
      _ = ∑ c ∈ NL, (treeCutF T hT r c - 1) + ∑ c ∈ I, treeCutH T hT r c := by
          convert sum_nonLeaf_children_split hT r x hI_sub
            (fun c ↦ treeCutF T hT r c - 1) (treeCutH T hT r)
  have hsum_take : ∑ c ∈ I, treeCutH T hT r c = ((L.take m).map (treeCutH T hT r)).sum :=
    List.sum_toFinset _ htake_nd
  dsimp only [m] at htarget_eq hsum_take
  rw [hsum_eq, hsum_take, ← Nat.add_assoc, ← htarget_eq]

private lemma treeCut_bounded_step [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (cap : ℕ)
    (hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1)
    {L : List V} (hnd : L.Nodup) (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let m := min L.length cap
    let target := 1 + ((L.take m).map (treeCutG T hT r)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum
    (∀ F, IsSubtreeBoundedCut T hT r x cap F →
      Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent ≤ target) ∧
    (∃ F, IsSubtreeBoundedCut T hT r x cap F ∧
      Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent = target) := by
  classical
  dsimp only
  let m := min L.length cap
  let NL := nonLeafChildrenFinset T hT r x
  have htarget_eq := dp_target_identity hT cap hchild_ih hnd hmem
  dsimp only at htarget_eq
  have hGH_eq : ∀ {c : V}, c ∈ NL →
      treeCutG T hT r c = (treeCutF T hT r c - 1) + treeCutH T hT r c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hchild_ih c hc
    dsimp [treeCutH]
    omega
  constructor
  · intro F hF
    rw [deleteEdges_sector_ncard_components hT r x F]
    let I := NL.filter (fun c ↦ ∃ hc : hT.IsChild r x c,
      s(⟨x, hT.self_mem_sector r x⟩, ⟨c, hc.isAncestor⟩) ∈ F)
    have hI_sub : I ⊆ NL := Finset.filter_subset _ _
    have hI_card : I.card ≤ cap := by
      have hbd := ((isSubtreeBoundedCut_iff_ncard hT r x cap F).mp hF).2.2
      rw [ncard_deleteEdges_compl_self hT r x F] at hbd
      let A := {c ∈ (hT.childrenFinset r x).attach |
        s(⟨x, hT.self_mem_sector r x⟩,
          ⟨c.1, ((hT.mem_childrenFinset_iff).mp c.2).isAncestor⟩) ∈ F}
      have hsub_img : I ⊆ A.image Subtype.val := by
        intro c hc
        obtain ⟨hc_nl, hc_child, hc_F⟩ := Finset.mem_filter.mp hc
        have hc_mem : c ∈ hT.childrenFinset r x :=
          nonLeafChildrenFinset_subset_childrenFinset hT r x hc_nl
        refine Finset.mem_image.mpr ⟨⟨c, hc_mem⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
        exact hc_F
      exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans hbd
    have hterm_le : ∀ c : hT.childrenFinset r x,
        (let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
         let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
         if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
           Nat.card Gc.ConnectedComponent
         else
           Nat.card Gc.ConnectedComponent - 1) ≤
        if c.1 ∈ NL then
          (treeCutF T hT r c.1 - 1) + (if c.1 ∈ I then treeCutH T hT r c.1 else 0)
        else 0 := by
      intro c
      dsimp only
      have hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
      have hres := isSubtreeBoundedCut_restrict hT hF hc
      by_cases hnl : c.1 ∈ NL
      · simp only [eq_true hnl, ite_true]
        have hres_nl := hres.2 hnl
        dsimp only at hres_nl
        by_cases hmem : s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F
        · have hcI : c.1 ∈ I := Finset.mem_filter.mpr ⟨hnl, hc, hmem⟩
          simp only [eq_true hmem, ite_true] at hres_nl ⊢
          simp only [eq_true hcI, ite_true]
          have hbdd : BddAbove {k : ℕ | ∃ Fc : Set (Sym2 (hT.sector r c.1)),
              IsSubtreeGCut T hT r c.1 Fc ∧
                k = Nat.card ((T.induce (hT.sector r c.1)).deleteEdges Fc).ConnectedComponent} := by
            obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r c.1
            exact ⟨M, fun k ⟨Fc, _, hk⟩ ↦ hM ⟨Fc, hk⟩⟩
          have hle_G : Nat.card ((T.induce (hT.sector r c.1)).deleteEdges
              (restrictSectorEdges hc F)).ConnectedComponent ≤ treeCutG T hT r c.1 :=
            le_csSup hbdd ⟨restrictSectorEdges hc F, hres_nl, rfl⟩
          rw [hGH_eq hnl] at hle_G
          exact hle_G
        · have hcI : c.1 ∉ I := fun h ↦ hmem ((Finset.mem_filter.mp h).2.2)
          simp only [eq_false hmem, ite_false] at hres_nl ⊢
          simp only [eq_false hcI, ite_false, Nat.add_zero]
          have hbdd : BddAbove {k : ℕ | ∃ Fc : Set (Sym2 (hT.sector r c.1)),
              IsSubtreeFCut T hT r c.1 Fc ∧
                k = Nat.card ((T.induce (hT.sector r c.1)).deleteEdges Fc).ConnectedComponent} := by
            obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r c.1
            exact ⟨M, fun k ⟨Fc, _, hk⟩ ↦ hM ⟨Fc, hk⟩⟩
          have hle_F : Nat.card ((T.induce (hT.sector r c.1)).deleteEdges
              (restrictSectorEdges hc F)).ConnectedComponent ≤ treeCutF T hT r c.1 :=
            le_csSup hbdd ⟨restrictSectorEdges hc F, hres_nl, rfl⟩
          omega
      · simp only [eq_false hnl, ite_false]
        have hnotF := hres.1 hnl
        simp only [eq_false hnotF, ite_false, card_leaf_sector_components hT hc hnl _]
        rfl
    have hsum_le :
        (∑ c : hT.childrenFinset r x,
          let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
          let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
          if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
            Nat.card Gc.ConnectedComponent
          else
            Nat.card Gc.ConnectedComponent - 1) ≤
        ∑ c ∈ hT.childrenFinset r x,
          if c ∈ NL then
            (treeCutF T hT r c - 1) + (if c ∈ I then treeCutH T hT r c else 0)
          else 0 := by
      calc _ ≤ ∑ c : hT.childrenFinset r x,
            if c.1 ∈ NL then
              (treeCutF T hT r c.1 - 1) + (if c.1 ∈ I then treeCutH T hT r c.1 else 0)
            else 0 := Finset.sum_le_sum fun c _ ↦ hterm_le c
        _ = _ := by rw [← Finset.sum_coe_sort (hT.childrenFinset r x)]
    have hsum_split :
        (∑ c ∈ hT.childrenFinset r x,
          if c ∈ NL then
            (treeCutF T hT r c - 1) + (if c ∈ I then treeCutH T hT r c else 0)
          else 0) =
        ∑ c ∈ NL, (treeCutF T hT r c - 1) + ∑ c ∈ I, treeCutH T hT r c :=
      sum_nonLeaf_children_split hT r x hI_sub _ _
    have htake_bound : ∑ c ∈ I, treeCutH T hT r c ≤ ((L.take m).map (treeCutH T hT r)).sum :=
      sum_subset_le_sum_take (treeCutH T hT r) hnd hsort (fun c hc ↦ (hmem c).mpr (hI_sub hc))
        hI_card
    dsimp only [m] at htarget_eq htake_bound
    calc 1 + (∑ c : hT.childrenFinset r x,
          let hc : hT.IsChild r x c.1 := (hT.mem_childrenFinset_iff).mp c.2
          let Gc := (T.induce (hT.sector r c.1)).deleteEdges (restrictSectorEdges hc F)
          if s(⟨x, hT.self_mem_sector r x⟩, ⟨c.1, hc.isAncestor⟩) ∈ F then
            Nat.card Gc.ConnectedComponent
          else
            Nat.card Gc.ConnectedComponent - 1)
        ≤ 1 + ∑ c ∈ hT.childrenFinset r x,
            if c ∈ NL then
              (treeCutF T hT r c - 1) + (if c ∈ I then treeCutH T hT r c else 0)
            else 0 := Nat.add_le_add_left hsum_le 1
      _ = 1 + (∑ c ∈ NL, (treeCutF T hT r c - 1) + ∑ c ∈ I, treeCutH T hT r c) := by
          rw [hsum_split]
      _ ≤ 1 + (∑ c ∈ NL, (treeCutF T hT r c - 1) +
            ((L.take (min L.length cap)).map (treeCutH T hT r)).sum) :=
          Nat.add_le_add_left (Nat.add_le_add_left htake_bound _) 1
      _ = 1 + ((L.take (min L.length cap)).map (treeCutG T hT r)).sum +
            ((L.drop (min L.length cap)).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
          rw [← Nat.add_assoc, ← htarget_eq]
  · let I := (L.take m).toFinset
    have htake_nd : (L.take m).Nodup := hnd.sublist (List.take_sublist m L)
    have hI_sub : I ⊆ NL := fun c hc ↦ (hmem c).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))
    have hI_card : I.card ≤ cap := by
      rw [List.toFinset_card_of_nodup htake_nd, List.length_take]
      exact (Nat.min_le_left m L.length).trans (Nat.min_le_right L.length cap)
    let chooseFc (c : V) (hc : hT.IsChild r x c) : Set (Sym2 (hT.sector r c)) :=
      if hcnl : c ∈ NL then
        if c ∈ I then
          (exists_treeCutG_witness hT (by
            have hdeg_c := (mem_nonLeafChildrenFinset_iff.mp hcnl).2
            have hch := card_childrenFinset_ne hT hc.ne_root
            omega)).choose
        else (exists_treeCutF_witness hT r c).choose
      else ∅
    have hFc_cut : ∀ c (hc : hT.IsChild r x c),
        if c ∈ NL then
          IsSubtreeBoundedCut T hT r c (if c ∈ I then T.degree c / 2 - 1 else T.degree c / 2)
            (chooseFc c hc)
        else chooseFc c hc = ∅ := by
      intro c hc
      dsimp only [chooseFc]
      split_ifs with hcnl hcI
      · have hdeg_c := (mem_nonLeafChildrenFinset_iff.mp hcnl).2
        have hch := card_childrenFinset_ne hT hc.ne_root
        have hspec := (exists_treeCutG_witness hT
          (by omega : 1 ≤ (hT.childrenFinset r c).card)).choose_spec.1
        exact (isSubtreeGCut_iff_boundedCut hT hc.ne_root hdeg_c _).mp hspec
      · have hspec := (exists_treeCutF_witness hT r c).choose_spec.1
        exact (isSubtreeFCut_iff_boundedCut hT hc.ne_root _).mp hspec
      · rfl
    have hFc_card : ∀ c (hc : hT.IsChild r x c), c ∈ NL →
        Nat.card ((T.induce (hT.sector r c)).deleteEdges (chooseFc c hc)).ConnectedComponent =
          if c ∈ I then treeCutG T hT r c else treeCutF T hT r c := by
      intro c hc hcnl
      dsimp only [chooseFc]
      split_ifs
      · have hdeg_c := (mem_nonLeafChildrenFinset_iff.mp hcnl).2
        have hch := card_childrenFinset_ne hT hc.ne_root
        exact (exists_treeCutG_witness hT
          (by omega : 1 ≤ (hT.childrenFinset r c).card)).choose_spec.2
      · exact (exists_treeCutF_witness hT r c).choose_spec.2
    refine ⟨assembleSectorEdges I chooseFc,
      isSubtreeBoundedCut_assemble hT hI_sub hI_card chooseFc hFc_cut,
      card_components_assemble_dp hT cap hchild_ih hnd hmem chooseFc hFc_card⟩

private lemma exists_sorted_nonLeafChildren [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r x : V)
    (hvals : ∀ y ∈ nonLeafChildrenFinset T hT r x,
      treeCutH T hT r y = 0 ∨ treeCutH T hT r y = 1) :
    ∃ L : List V, L.Nodup ∧ (∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x) ∧
      L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a) := by
  classical
  let s := nonLeafChildrenFinset T hT r x
  let L₁ := (s.filter (fun y ↦ treeCutH T hT r y = 1)).toList
  let L₀ := (s.filter (fun y ↦ treeCutH T hT r y = 0)).toList
  have hL₁_val : ∀ a ∈ L₁, treeCutH T hT r a = 1 := fun a ha ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
  have hL₀_val : ∀ a ∈ L₀, treeCutH T hT r a = 0 := fun a ha ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
  refine ⟨L₁ ++ L₀, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha₁ b hb₀ hab ↦ ?_⟩
    subst hab
    have := hL₁_val a ha₁
    have := hL₀_val a hb₀
    omega
  · intro y
    simp only [List.mem_append, Finset.mem_toList, Finset.mem_filter, L₁, L₀]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases hvals y hy with h0 | h1
      · exact Or.inr ⟨hy, h0⟩
      · exact Or.inl ⟨hy, h1⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      rw [hL₁_val _ (List.getElem_mem hi), hL₁_val _ (List.getElem_mem hj)]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      rw [hL₀_val _ (List.getElem_mem hi), hL₀_val _ (List.getElem_mem hj)]
    · rw [hL₁_val a ha, hL₀_val b hb]
      omega

private lemma treeCutF_eq_of_bounded_step [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r)
    (hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1)
    {L : List V} (hnd : L.Nodup) (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let m := min L.length (T.degree x / 2)
    treeCutF T hT r x = 1 + ((L.take m).map (treeCutG T hT r)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  dsimp only
  obtain ⟨hub, F, hF_cut, hF_card⟩ :=
    treeCut_bounded_step hT (T.degree x / 2) hchild_ih hnd hmem hsort
  let S := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeFCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  have hmem_S : (1 + ((L.take (min L.length (T.degree x / 2))).map (treeCutG T hT r)).sum +
      ((L.drop (min L.length (T.degree x / 2))).map (fun y ↦ treeCutF T hT r y - 1)).sum) ∈ S :=
    ⟨F, (isSubtreeFCut_iff_boundedCut hT hxr F).mpr hF_cut, hF_card.symm⟩
  apply le_antisymm
  · refine csSup_le ⟨_, hmem_S⟩ ?_
    rintro k ⟨F', hF', rfl⟩
    exact hub F' ((isSubtreeFCut_iff_boundedCut hT hxr F').mp hF')
  · have hbdd : BddAbove S := by
      obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r x
      exact ⟨M, fun k ⟨F', _, hk⟩ ↦ hM ⟨F', hk⟩⟩
    exact le_csSup hbdd hmem_S

private lemma treeCutG_eq_of_bounded_step [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x)
    (hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1)
    {L : List V} (hnd : L.Nodup) (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let m := min L.length (T.degree x / 2 - 1)
    treeCutG T hT r x = 1 + ((L.take m).map (treeCutG T hT r)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  dsimp only
  obtain ⟨hub, F, hF_cut, hF_card⟩ :=
    treeCut_bounded_step hT (T.degree x / 2 - 1) hchild_ih hnd hmem hsort
  let S := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeGCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  have hmem_S : (1 + ((L.take (min L.length (T.degree x / 2 - 1))).map (treeCutG T hT r)).sum +
      ((L.drop (min L.length (T.degree x / 2 - 1))).map (fun y ↦ treeCutF T hT r y - 1)).sum) ∈
      S :=
    ⟨F, (isSubtreeGCut_iff_boundedCut hT hxr hdeg F).mpr hF_cut, hF_card.symm⟩
  apply le_antisymm
  · refine csSup_le ⟨_, hmem_S⟩ ?_
    rintro k ⟨F', hF', rfl⟩
    exact hub F' ((isSubtreeGCut_iff_boundedCut hT hxr hdeg F').mp hF')
  · have hbdd : BddAbove S := by
      obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r x
      exact ⟨M, fun k ⟨F', _, hk⟩ ↦ hM ⟨F', hk⟩⟩
    exact le_csSup hbdd hmem_S

private lemma treeCut_nonLeaf_props [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    ∀ (n : ℕ) (x : V), (sectorFinset T hT r x).card = n → x ≠ r → 1 < T.degree x →
      1 ≤ treeCutG T hT r x ∧ treeCutG T hT r x ≤ treeCutF T hT r x ∧
        treeCutF T hT r x ≤ treeCutG T hT r x + 1 := by
  intro n
  refine Nat.strongRecOn (motive := fun k ↦ ∀ x : V, (sectorFinset T hT r x).card = k →
      x ≠ r → 1 < T.degree x → 1 ≤ treeCutG T hT r x ∧ treeCutG T hT r x ≤ treeCutF T hT r x ∧
        treeCutF T hT r x ≤ treeCutG T hT r x + 1) n ?_
  intro k ih x hcard hxr hdeg
  have hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r x,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1 := by
    intro c hc
    obtain ⟨hc_child, hc_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hc
    have hlt : (sectorFinset T hT r c).card < k := hcard ▸ card_sectorFinset_lt_of_isChild hc_child
    exact ih _ hlt c rfl hc_child.ne_root hc_deg
  have hvals : ∀ y ∈ nonLeafChildrenFinset T hT r x,
      treeCutH T hT r y = 0 ∨ treeCutH T hT r y = 1 := by
    intro y hy
    obtain ⟨_, h2, h3⟩ := hchild_ih y hy
    dsimp [treeCutH]
    omega
  obtain ⟨L, hnd, hmem, hsort⟩ := exists_sorted_nonLeafChildren hT r x hvals
  have hF := treeCutF_eq_of_bounded_step hT hxr hchild_ih hnd hmem hsort
  have hG := treeCutG_eq_of_bounded_step hT hxr hdeg hchild_ih hnd hmem hsort
  have hch : 1 ≤ (hT.childrenFinset r x).card := by
    have := card_childrenFinset_ne hT hxr
    omega
  have hG1 : 1 ≤ treeCutG T hT r x := treeCutG_ge_one hT hch
  refine ⟨hG1, ?_⟩
  let c := T.degree x / 2
  have hc1 : 1 ≤ c := by omega
  by_cases hlen : L.length ≤ c - 1
  · have hm1 : min L.length c = L.length := min_eq_left (by omega)
    have hm2 : min L.length (c - 1) = L.length := min_eq_left hlen
    dsimp only at hF hG
    rw [hm1] at hF
    rw [hm2] at hG
    omega
  · have hc_le : c ≤ L.length := by omega
    have hcm1_lt : c - 1 < L.length := by omega
    have hm1 : min L.length c = c := min_eq_right hc_le
    have hm2 : min L.length (c - 1) = c - 1 := min_eq_right (by omega)
    dsimp only at hF hG
    rw [hm1] at hF
    rw [hm2] at hG
    have htake : L.take c = L.take (c - 1) ++ [L[c - 1]] := by
      have hsucc : c = (c - 1) + 1 := by omega
      conv_lhs => rw [hsucc, List.take_add_one, List.getElem?_eq_getElem hcm1_lt]
      rfl
    have hdrop : L.drop (c - 1) = L[c - 1] :: L.drop c := by
      have h : L[c - 1] :: L.drop (c - 1 + 1) = L.drop (c - 1) :=
        List.cons_getElem_drop_succ (h := hcm1_lt)
      rw [← h, show c - 1 + 1 = c by omega]
    have hy_mem : L[c - 1] ∈ nonLeafChildrenFinset T hT r x :=
      (hmem _).mp (List.getElem_mem hcm1_lt)
    obtain ⟨hy1, hy2, hy3⟩ := hchild_ih _ hy_mem
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hF
    rw [hdrop, List.map_cons, List.sum_cons] at hG
    omega

/-- For any vertex `x`, `treeCutG T hT r x ≤ treeCutF T hT r x`. -/
theorem treeCutG_le_treeCutF [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) :
    treeCutG T hT r x ≤ treeCutF T hT r x := by
  let S_G := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeGCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  let S_F := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
    IsSubtreeFCut T hT r x F ∧
      k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent}
  by_cases hne : S_G.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨F, hF, rfl⟩
    have hbdd : BddAbove S_F := by
      obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r x
      exact ⟨M, fun m ⟨F', _, hm⟩ ↦ hM ⟨F', hm⟩⟩
    have hF' : IsSubtreeFCut T hT r x F := by
      rw [isSubtreeGCut_iff_ncard] at hF
      rw [isSubtreeFCut_iff_ncard]
      exact ⟨hF.1, hF.2.1, by omega⟩
    exact le_csSup hbdd ⟨F, hF', rfl⟩
  · have hbot : treeCutG T hT r x = 0 := by
      have hem : {k : ℕ | ∃ F : Set (Sym2 (hT.sector r x)),
          IsSubtreeGCut T hT r x F ∧
            k = Nat.card ((T.induce (hT.sector r x)).deleteEdges F).ConnectedComponent} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      dsimp [treeCutG]
      simp [hem]
    omega

/-- For every non-root non-leaf vertex `x`, `treeCutF T hT r x ≤ treeCutG T hT r x + 1` and
`1 ≤ treeCutG T hT r x`. -/
theorem treeCutF_le_treeCutG_add_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x) :
    1 ≤ treeCutG T hT r x ∧ treeCutF T hT r x ≤ treeCutG T hT r x + 1 := by
  obtain ⟨h1, _, h3⟩ := treeCut_nonLeaf_props hT r _ x rfl hxr hdeg
  exact ⟨h1, h3⟩

/-- For every non-root non-leaf vertex `x`, `treeCutH T hT r x ∈ {0, 1}`. -/
theorem treeCutH_eq_zero_or_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x) :
    treeCutH T hT r x = 0 ∨ treeCutH T hT r x = 1 := by
  obtain ⟨_, h2, h3⟩ := treeCut_nonLeaf_props hT r _ x rfl hxr hdeg
  dsimp [treeCutH]
  omega

/-- Exact postorder DP recurrence for `treeCutF` at any non-root vertex `x ≠ r`, for any
`treeCutH`-nonincreasing enumeration `L` of `nonLeafChildrenFinset T hT r x`. -/
theorem treeCutF_eq_dp [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) {L : List V} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let m := min L.length (T.degree x / 2)
    treeCutF T hT r x = 1 + ((L.take m).map (treeCutG T hT r)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  refine treeCutF_eq_of_bounded_step hT hxr ?_ hnd hmem hsort
  intro c hc
  obtain ⟨hc_child, hc_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hc
  exact treeCut_nonLeaf_props hT r _ c rfl hc_child.ne_root hc_deg

/-- Exact postorder DP recurrence for `treeCutG` at any non-root non-leaf vertex `x ≠ r`, for
any `treeCutH`-nonincreasing enumeration `L` of `nonLeafChildrenFinset T hT r x`. -/
theorem treeCutG_eq_dp [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x) {L : List V} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let m := min L.length (T.degree x / 2 - 1)
    treeCutG T hT r x = 1 + ((L.take m).map (treeCutG T hT r)).sum +
      ((L.drop m).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  refine treeCutG_eq_of_bounded_step hT hxr hdeg ?_ hnd hmem hsort
  intro c hc
  obtain ⟨hc_child, hc_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hc
  exact treeCut_nonLeaf_props hT r _ c rfl hc_child.ne_root hc_deg

/-- Un-clamped `d ≤ c - 1` branch of the postorder DP recurrence: `treeCutF = treeCutG` and
`treeCutH = 1`. -/
theorem treeCut_eq_of_le_sub_one [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x) {L : List V} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a))
    (hlen : L.length ≤ T.degree x / 2 - 1) :
    treeCutF T hT r x = 1 + (L.map (treeCutG T hT r)).sum ∧
      treeCutG T hT r x = 1 + (L.map (treeCutG T hT r)).sum ∧
      treeCutH T hT r x = 1 := by
  have hF := treeCutF_eq_dp hT hxr hnd hmem hsort
  have hG := treeCutG_eq_dp hT hxr hdeg hnd hmem hsort
  have hc1 : 1 ≤ T.degree x / 2 := by omega
  have hm1 : min L.length (T.degree x / 2) = L.length := min_eq_left (by omega)
  have hm2 : min L.length (T.degree x / 2 - 1) = L.length := min_eq_left hlen
  dsimp only at hF hG
  rw [hm1, List.take_length, List.drop_length, List.map_nil, List.sum_nil, Nat.add_zero] at hF
  rw [hm2, List.take_length, List.drop_length, List.map_nil, List.sum_nil, Nat.add_zero] at hG
  refine ⟨hF, hG, ?_⟩
  dsimp [treeCutH]
  omega

/-- Un-clamped `d ≥ c` branch of the postorder DP recurrence. -/
theorem treeCut_eq_of_ge [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r x : V} (hxr : x ≠ r) (hdeg : 1 < T.degree x) {L : List V} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r x)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a))
    (hlen : T.degree x / 2 ≤ L.length) :
    let c := T.degree x / 2
    treeCutF T hT r x = 1 + ((L.take c).map (treeCutG T hT r)).sum +
        ((L.drop c).map (fun y ↦ treeCutF T hT r y - 1)).sum ∧
      treeCutG T hT r x = 1 + ((L.take (c - 1)).map (treeCutG T hT r)).sum +
        ((L.drop (c - 1)).map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  have hF := treeCutF_eq_dp hT hxr hnd hmem hsort
  have hG := treeCutG_eq_dp hT hxr hdeg hnd hmem hsort
  dsimp only at hF hG ⊢
  rw [min_eq_right hlen] at hF
  rw [min_eq_right (by omega)] at hG
  exact ⟨hF, hG⟩

private lemma ncard_rootSector_deleteEdges_compl {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (F : Set (Sym2 (hT.sector r r))) (z : hT.sector r r) :
    (((T.induce (hT.sector r r)).deleteEdges Fᶜ).neighborSet z).ncard =
      ((T.deleteEdges (Sym2.map (rootSectorEquiv hT r) '' F)ᶜ).neighborSet z.1).ncard := by
  classical
  let er := rootSectorEquiv hT r
  let F' := Sym2.map er '' F
  have himg : er '' ((T.induce (hT.sector r r)).deleteEdges Fᶜ).neighborSet z =
      (T.deleteEdges F'ᶜ).neighborSet z.1 := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
      Set.mem_compl_iff, not_not, F']
    constructor
    · rintro ⟨u, ⟨hadj, huF⟩, rfl⟩
      exact ⟨hadj, s(z, u), huF, rfl⟩
    · rintro ⟨hadj, e', he', heq⟩
      refine ⟨er.symm w, ⟨hadj, ?_⟩, rfl⟩
      have hinj_m := Sym2.map.injective er.injective
      have heq' : Sym2.map er e' = Sym2.map er s(z, er.symm w) := by
        dsimp only [er, rootSectorEquiv] at *
        simpa using heq
      rwa [← hinj_m heq']
  rw [← himg, Set.ncard_image_of_injective _ er.injective]

/-- Pushing a cut `F` on `hT.sector r r` forward across `rootSectorEquiv hT r` preserves the
number of connected components after deleting `F`. -/
theorem card_deleteEdges_map_rootSectorEquiv {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (F : Set (Sym2 (hT.sector r r))) :
    Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent =
      Nat.card (T.deleteEdges (Sym2.map (rootSectorEquiv hT r) '' F)).ConnectedComponent := by
  let er := rootSectorEquiv hT r
  let iso : (T.induce (hT.sector r r)).deleteEdges F ≃g
      T.deleteEdges (Sym2.map er '' F) :=
    { toEquiv := er
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.comap_adj, Set.mem_image]
        constructor
        · rintro ⟨hadj, hnot⟩
          exact ⟨hadj, fun hmem ↦ hnot ⟨s(a, b), hmem, rfl⟩⟩
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, fun ⟨e', he', heq⟩ ↦ hnot ?_⟩
          have hinj_m := Sym2.map.injective er.injective
          have heq' : Sym2.map er e' = Sym2.map er s(a, b) := heq
          rwa [← hinj_m heq'] }
  exact Nat.card_congr iso.connectedComponentEquiv

/-- Pushing a root-sector bounded cut `F` forward across `rootSectorEquiv hT r` yields a
cut-$(s, \leqslant)$ subgraph of `T` with `s` equal to its number of connected components. -/
theorem isCutSLeSubgraph_of_rootBoundedCut [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {r : V} {F : Set (Sym2 (hT.sector r r))}
    (hF : IsSubtreeBoundedCut T hT r r (T.degree r / 2) F) :
    IsCutSLeSubgraph T
      (Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent)
      (Sym2.map (rootSectorEquiv hT r) '' F) := by
  classical
  let er := rootSectorEquiv hT r
  let F' := Sym2.map er '' F
  rw [isCutSLeSubgraph_iff]
  have hF_nc := (isSubtreeBoundedCut_iff_ncard hT r r (T.degree r / 2) F).mp hF
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro e ⟨e', he', rfl⟩
    rcases e' with ⟨a, b⟩
    exact hF_nc.1 he'
  · have _ : Nonempty (hT.sector r r) := ⟨⟨r, hT.self_mem_sector r r⟩⟩
    exact Nat.card_pos
  · rw [card_deleteEdges_map_rootSectorEquiv]
  · intro x
    let z := er.symm x.1
    have hz1 : z.1 = x.1 := rfl
    have hT_deg : (T.neighborSet x.1).ncard = T.degree x.1 := SimpleGraph.ncard_neighborSet T x.1
    rw [ncard_cutEdgeSubgraph_eq_deleteEdges_compl, ← hz1, ← ncard_rootSector_deleteEdges_compl]
    by_cases hzr : z.1 = r
    · have hz_eq : z = ⟨r, hT.self_mem_sector r r⟩ := Subtype.ext hzr
      rw [hz_eq]
      have hbd := hF_nc.2.2
      dsimp only
      have hTr_deg : (T.neighborSet r).ncard = T.degree r := SimpleGraph.ncard_neighborSet T r
      omega
    · exact hF_nc.2.1 z hzr

/-- `treeCutRoot T hT r` equals `sSup {s | ∃ F, IsCutSLeSubgraph T s F}`. -/
theorem treeCutRoot_eq_sSup_isCutSLeSubgraph [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    treeCutRoot T hT r = sSup {s : ℕ | ∃ F : Set (Sym2 V), IsCutSLeSubgraph T s F} := by
  classical
  let S_root := {s : ℕ | ∃ F : Set (Sym2 V), IsCutSLeSubgraph T s F}
  let S_bnd := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r r)),
    IsSubtreeBoundedCut T hT r r (T.degree r / 2) F ∧
      k = Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent}
  let er := rootSectorEquiv hT r
  have hS_bnd_ne : S_bnd.Nonempty := by
    refine ⟨_, ∅, ?_, rfl⟩
    rw [isSubtreeBoundedCut_iff_ncard]
    refine ⟨Set.empty_subset _, fun z _ ↦ ?_, ?_⟩
    · have hdeg : ((T.induce (hT.sector r r)).deleteEdges (∅ᶜ : Set _)).neighborSet z = ∅ := by
        ext w; simp
      rw [hdeg, Set.ncard_empty]
      omega
    · have hdeg : ((T.induce (hT.sector r r)).deleteEdges (∅ᶜ : Set _)).neighborSet
          ⟨r, hT.self_mem_sector r r⟩ = ∅ := by
        ext w; simp
      rw [hdeg, Set.ncard_empty]
      omega
  have hS_bnd_bdd : BddAbove S_bnd := by
    obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r r
    exact ⟨M, fun k ⟨F, _, hk⟩ ↦ hM ⟨F, hk⟩⟩
  have hS_root_ne : S_root.Nonempty := by
    refine ⟨1, ∅, (isCutSLeSubgraph_iff).mpr ⟨⟨Set.empty_subset _, le_rfl, ?_⟩, ?_⟩⟩
    · have _ : Nonempty V := hT.connected.nonempty
      exact Nat.card_pos
    · rintro ⟨v, e, he, _⟩
      exact (Set.notMem_empty e he).elim
  have hS_root_bdd : BddAbove S_root := by
    have _ : Nonempty V := hT.connected.nonempty
    refine ⟨majorityCChromaticNum T, fun s ⟨F', hF'⟩ ↦ ?_⟩
    exact (le_majorityCChromaticNum_iff_exists_isCutSLeSubgraph T
      ((isCutSLeSubgraph_iff.mp hF').1).2.1).mpr ⟨F', hF'⟩
  rw [treeCutRoot_def]
  apply le_antisymm
  · refine csSup_le hS_bnd_ne ?_
    rintro k ⟨F, hF, rfl⟩
    exact le_csSup hS_root_bdd ⟨Sym2.map er '' F, isCutSLeSubgraph_of_rootBoundedCut hT hF⟩
  · refine csSup_le hS_root_ne ?_
    rintro s ⟨F', hF'⟩
    rw [isCutSLeSubgraph_iff] at hF'
    obtain ⟨⟨hF'_sub, hs1, hs_comp⟩, hdeg_bnd⟩ := hF'
    let F : Set (Sym2 (hT.sector r r)) := Sym2.map er.symm '' F'
    have hF_img : Sym2.map er '' F = F' := by
      ext e
      simp only [Set.mem_image, F, exists_exists_and_eq_and]
      constructor
      · rintro ⟨e', he', rfl⟩
        rcases e' with ⟨a, b⟩
        simpa using he'
      · intro he
        refine ⟨e, he, ?_⟩
        rcases e with ⟨a, b⟩
        simp
    have hF_bnd : IsSubtreeBoundedCut T hT r r (T.degree r / 2) F := by
      rw [isSubtreeBoundedCut_iff_ncard]
      refine ⟨?_, ?_, ?_⟩
      · rintro e ⟨e', he', rfl⟩
        rcases e' with ⟨a, b⟩
        exact hF'_sub he'
      · intro z _
        rw [ncard_rootSector_deleteEdges_compl, hF_img]
        by_cases hinc : ∃ e ∈ F', z.1 ∈ e
        · have hb := hdeg_bnd ⟨z.1, hinc⟩
          dsimp only at hb
          rwa [ncard_cutEdgeSubgraph_eq_deleteEdges_compl] at hb
        · have hdeg0 : (T.deleteEdges F'ᶜ).neighborSet z.1 = ∅ := by
            ext w
            simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.mem_neighborSet,
              SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
            rintro ⟨_, hw⟩
            exact hinc ⟨s(z.1, w), hw, Sym2.mem_mk_left z.1 w⟩
          rw [hdeg0, Set.ncard_empty]
          omega
      · rw [ncard_rootSector_deleteEdges_compl, hF_img]
        dsimp only
        have hT_deg : (T.neighborSet r).ncard = T.degree r := SimpleGraph.ncard_neighborSet T r
        by_cases hinc : ∃ e ∈ F', r ∈ e
        · have hb := hdeg_bnd ⟨r, hinc⟩
          dsimp only at hb
          rw [ncard_cutEdgeSubgraph_eq_deleteEdges_compl] at hb
          change 2 * ((T.deleteEdges F'ᶜ).neighborSet r).ncard ≤ (T.neighborSet r).ncard at hb
          omega
        · have hdeg0 : (T.deleteEdges F'ᶜ).neighborSet r = ∅ := by
            ext w
            simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.mem_neighborSet,
              SimpleGraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
            rintro ⟨_, hw⟩
            exact hinc ⟨s(r, w), hw, Sym2.mem_mk_left r w⟩
          rw [hdeg0, Set.ncard_empty]
          omega
    have hs_le : s ≤ Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent := by
      rwa [card_deleteEdges_map_rootSectorEquiv, hF_img]
    exact hs_le.trans (le_csSup hS_bnd_bdd ⟨F, hF_bnd, rfl⟩)

/-- The semantic root DP optimum equals `majorityCChromaticNum T`. -/
theorem treeCutRoot_eq_majorityCChromaticNum [Fintype V] (T : SimpleGraph V) [T.LocallyFinite]
    (hT : T.IsTree) (r : V) :
    treeCutRoot T hT r = majorityCChromaticNum T := by
  have _ : Nonempty V := hT.connected.nonempty
  rw [treeCutRoot_eq_sSup_isCutSLeSubgraph, majorityCChromaticNum_eq_sSup_isCutSLeSubgraph]

/-- Exact root DP formula with clamped cutoff `c' = min L.length (T.degree r / 2)`. -/
theorem treeCutRoot_eq_dp [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (r : V) {L : List V} (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ y ∈ nonLeafChildrenFinset T hT r r)
    (hsort : L.Pairwise (fun a b ↦ treeCutH T hT r b ≤ treeCutH T hT r a)) :
    let c' := min L.length (T.degree r / 2)
    treeCutRoot T hT r = 1 + ((L.take c').map (treeCutG T hT r)).sum +
      ((L.drop c').map (fun y ↦ treeCutF T hT r y - 1)).sum := by
  have hchild_ih : ∀ c ∈ nonLeafChildrenFinset T hT r r,
      1 ≤ treeCutG T hT r c ∧ treeCutG T hT r c ≤ treeCutF T hT r c ∧
        treeCutF T hT r c ≤ treeCutG T hT r c + 1 := by
    intro c hc
    obtain ⟨hc_child, hc_deg⟩ := mem_nonLeafChildrenFinset_iff.mp hc
    exact treeCut_nonLeaf_props hT r _ c rfl hc_child.ne_root hc_deg
  obtain ⟨hub, F, hF_cut, hF_card⟩ :=
    treeCut_bounded_step hT (T.degree r / 2) hchild_ih hnd hmem hsort
  rw [treeCutRoot_def]
  dsimp only
  let S := {k : ℕ | ∃ F : Set (Sym2 (hT.sector r r)),
    IsSubtreeBoundedCut T hT r r (T.degree r / 2) F ∧
      k = Nat.card ((T.induce (hT.sector r r)).deleteEdges F).ConnectedComponent}
  have hmem_S : (1 + ((L.take (min L.length (T.degree r / 2))).map (treeCutG T hT r)).sum +
      ((L.drop (min L.length (T.degree r / 2))).map (fun y ↦ treeCutF T hT r y - 1)).sum) ∈ S :=
    ⟨F, hF_cut, hF_card.symm⟩
  apply le_antisymm
  · refine csSup_le ⟨_, hmem_S⟩ ?_
    rintro k ⟨F', hF', rfl⟩
    exact hub F' hF'
  · have hbdd : BddAbove S := by
      obtain ⟨M, hM⟩ := bddAbove_ncard_components hT r r
      exact ⟨M, fun k ⟨F', _, hk⟩ ↦ hM ⟨F', hk⟩⟩
    exact le_csSup hbdd hmem_S

end TreeDPSemantic

end Papers.arxiv_2604_20752
