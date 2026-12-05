module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.TripleCounterexamples

/-!
# Figure 2 Class Hierarchy, Box Representatives, Strict Separations & Non-Vacuity

This module formalizes the complete 12-class hierarchy and 15 solid inclusion arrows of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`), verifies the actual
illustrative networks drawn inside the boxes of `encoding-figs/class_inclusions.pdf`, proves that
all 15 solid inclusion arrows are strict (`⊂`) on the common 4-leaf set $X = \{7, 8, 9, 10\}$, and
establishes joint intended-domain non-vacuity across all network and DAG classes in Marc Hellmuth,
Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor
Constraints* (`arXiv:2606.16963v1`):

1. **Unrestricted Figure 2 classes & all 15 solid inclusion arrows**:
   `ClassDAG`, `ClassSF2LCARel`, `ClassNormalNet`, `ClassStrongNormal`, `ClassSepPhyloNormal`, and
   `ClassBinaryNormal` (complementing `ClassRegularBinaryClusters`, `ClassRegularClosedWH`,
   `ClassRegularLevelOne`, `ClassSepPhyloSFLevelOne`, `ClassSFBinaryLevelOne`, and
   `ClassPhyloTree`), together with `fig2_class_inclusions` proving all 15 solid arrows for an
   arbitrary leaf set $X$.
2. **Exact Box 1 drawing & complete 12-box strictness (`⊂`) on $X = \{7, 8, 9, 10\}$**:
   - `fig2SF2LCARelBox` and `fig2_sf2lcaRelBox_witness` verify the 9-vertex, 5-leaf drawing in
     the `"shortcut-free, 2-lca-relevant DAGs"` box of `encoding-figs/class_inclusions.pdf`.
   - `fig2DAGExample`, `fig2SF2LCARelExample`, `fig2NormalExample`, `fig2RegBinExample`,
     `fig2StrongNormalExample`, `fig2SepNormalExample`, `fig2ClosedWHExample`,
     `fig2SepLevelOneExample`, `fig6N`, `fig2RegLevelOneExample`, `fig2BinLevelOneExample`, and
     `fig2TreeExample` (with the 10 network boxes matching the exact graphs drawn in
     `encoding-figs/class_inclusions.pdf` up to leaf relabeling on $\{7, 8, 9, 10\}$) prove in
     `fig2_examples_and_strict_inclusions` that all 15 solid inclusion arrows in Figure 2 are
     strict (`⊂`).
3. **Joint intended-domain non-vacuity**:
   `intended_domain_nonvacuity` confirms simultaneous inhabitation of all ten classes in
   `\label{thm:classes-poly-recover-from-rel3}` and all twelve classes in Figure 2 on genuine
   reticulation networks and phylogenetic trees.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{fig:class-inclusions}`, `\label{thm:classes-poly-recover-from-rel3}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

section FigureTwoClasses

variable {V : Type*}

/-! ### 1. The 12 Classes and All 15 Solid Inclusion Arrows of Figure 2 -/

/-- Unrestricted Figure 2 top class: all DAGs on leaf set $X$. -/
def ClassDAG (X : Finset V) : Set (DAG V) :=
  {G | G.IsOn X}

/-- Unrestricted Figure 2 class: shortcut-free, 2-lca-relevant
DAGs on $X$ (without requiring the 2-lca-property). -/
def ClassSF2LCARel (X : Finset V) : Set (DAG V) :=
  {G | G.IsOn X ∧ G.IsShortcutFree ∧ G.IsTwoLCARelevant}

/-- Unrestricted Figure 2 class: normal networks on $X$. -/
def ClassNormalNet (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsNormal}

/-- Unrestricted Figure 2 class: strong-phylogenetic normal
networks on $X$ (without requiring the 2-lca-property). -/
def ClassStrongNormal (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsStrongPhylogenetic ∧ N.IsNormal}

/-- Unrestricted Figure 2 class: separated, phylogenetic normal
networks on $X$ (without requiring the 2-lca-property). -/
def ClassSepPhyloNormal (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧ N.IsNormal}

/-- Unrestricted Figure 2 class: binary normal networks on $X$
(without requiring the 2-lca-property). -/
def ClassBinaryNormal (X : Finset V) : Set (DAG V) :=
  {N | N.IsOn X ∧ N.IsNetwork ∧ N.IsBinary ∧ N.IsNormal}

/-- All 15 solid subclass-inclusion arrows depicted in Figure 2 (`\label{fig:class-inclusions}`,
`encoding-figs/class_inclusions.pdf`) hold for every leaf set $X$. -/
theorem fig2_class_inclusions [DecidableEq V] (X : Finset V) :
    ClassSF2LCARel X ⊆ ClassDAG X ∧
    ClassNormalNet X ⊆ ClassDAG X ∧
    ClassRegularBinaryClusters X ⊆ ClassSF2LCARel X ∧
    ClassStrongNormal X ⊆ ClassSF2LCARel X ∧
    ClassStrongNormal X ⊆ ClassNormalNet X ∧
    ClassSepPhyloNormal X ⊆ ClassNormalNet X ∧
    ClassRegularClosedWH X ⊆ ClassRegularBinaryClusters X ∧
    ClassRegularLevelOne X ⊆ ClassRegularClosedWH X ∧
    ClassRegularLevelOne X ⊆ ClassStrongNormal X ∧
    ClassSepPhyloSFLevelOne X ⊆ ClassSepPhyloNormal X ∧
    ClassBinaryNormal X ⊆ ClassSepPhyloNormal X ∧
    ClassPhyloTree X ⊆ ClassRegularLevelOne X ∧
    ClassPhyloTree X ⊆ ClassSepPhyloSFLevelOne X ∧
    ClassSFBinaryLevelOne X ⊆ ClassSepPhyloSFLevelOne X ∧
    ClassSFBinaryLevelOne X ⊆ ClassBinaryNormal X := by
  obtain ⟨_, h3_2, h3_6, h4_3, _, h6_5, _, _, h10_9, _, h4_9⟩ :=
    thm_classes_subclass_inclusions X
  refine ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, ?_, ?_, fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩,
    fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2.2⟩, h6_5, h3_6, ?_, ?_, ?_, h4_3, h4_9, h10_9, ?_⟩
  · rintro N ⟨hX, _, hreg, hBin⟩
    exact ⟨hX, hreg.isShortcutFree,
      (hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin).1⟩
  · rintro N ⟨hX, _, hSP, hN⟩
    exact ⟨hX, hN.2, hN.isTwoLCARelevant_of_isStrongPhylogenetic hSP⟩
  · intro N hN
    obtain ⟨hX, hNet, hSP, hNorm, _⟩ := h3_2 hN
    exact ⟨hX, hNet, hSP, hNorm⟩
  · rintro N ⟨hX, hNet, hSep, hP, hSF, hL1⟩
    exact ⟨hX, hNet, hSep, hP, DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hP hSF hL1⟩
  · rintro N ⟨hX, hNet, hBin, hNorm⟩
    exact ⟨hX, hNet, hBin.isSeparated, hBin.isPhylogenetic, hNorm⟩
  · rintro N ⟨hX, hNet, hSF, hBin, hL1⟩
    exact ⟨hX, hNet, hBin,
      DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hBin.isPhylogenetic hSF hL1⟩

/-- Converse of `\label{thm:regular-binary-is-2lca}`: every regular network that is 2-lca-relevant
and has the 2-lca-property has a binary clustering system. -/
theorem DAG.IsRegular.isBinaryClusterFamily_of_isTwoLCARelevant_of_hasTwoLCAProperty
    {N : DAG V} (hNet : N.IsNetwork) (hreg : N.IsRegular)
    (h2Rel : N.IsTwoLCARelevant) (h2Prop : N.HasTwoLCAProperty) :
    IsBinaryClusterFamily N.leaves N.clusters := by
  have hUMC : ∀ {x y u : V}, x ∈ N.leaves → y ∈ N.leaves → N.IsUniqueLCA x y u →
      IsUniqueMinimalCluster N.clusters (pairSet x y) (N.cluster u) := by
    intro x y u hx hy hu
    have huV : u ∈ N.V := hu.1.1.1.2.1
    have hCA_iff : ∀ w ∈ N.V, N.IsCommonAnc x y w ↔ pairSet x y ⊆ N.cluster w := by
      intro w hwV
      rw [DAG.isCommonAnc_def, hreg.anc_iff_cluster_subset (N.leaves_subset_V hx) hwV,
        hreg.anc_iff_cluster_subset (N.leaves_subset_V hy) hwV, N.cluster_leaf hx,
        N.cluster_leaf hy, singleton_subset_iff, singleton_subset_iff]
      refine ⟨fun ⟨hxw, hyw⟩ z hz ↦ ?_,
        fun hsub ↦ ⟨hsub (mem_pairSet.mpr (Or.inl rfl)), hsub (mem_pairSet.mpr (Or.inr rfl))⟩⟩
      rcases mem_pairSet.mp hz with rfl | rfl <;> assumption
    rcases N.isUniqueLCA_iff_least.mp hu with ⟨hCAu, hleast⟩
    rw [isUniqueMinimalCluster_iff, isMinimalCluster_iff]
    refine ⟨⟨DAG.mem_clusters.mpr ⟨u, huV, rfl⟩, (hCA_iff u huV).mp hCAu,
      fun M' hM'C hsub hsub' ↦ ?_⟩, fun M' hM' ↦ ?_⟩
    · rcases DAG.mem_clusters.mp hM'C with ⟨w, hwV, rfl⟩
      exact Subset.antisymm hsub' (N.cluster_mono (hleast w ((hCA_iff w hwV).mpr hsub)))
    · rcases DAG.mem_clusters.mp hM'.1 with ⟨w, hwV, rfl⟩
      exact (hM'.2.2 (N.cluster u) (DAG.mem_clusters.mpr ⟨u, huV, rfl⟩)
        ((hCA_iff u huV).mp hCAu)
        (N.cluster_mono (hleast w ((hCA_iff w hwV).mpr hM'.2.1)))).symm
  refine ⟨hNet.isClusterFamily_clusters, fun x hx y hy ↦ ?_, fun M hM ↦ ?_⟩
  · rcases h2Prop x hx y hy with ⟨u, hu⟩
    exact ⟨N.cluster u, hUMC hx hy hu⟩
  · rcases DAG.mem_clusters.mp hM with ⟨u, huV, rfl⟩
    rcases h2Rel u huV with ⟨x, hx, y, hy, hu⟩
    exact ⟨x, DAG.mem_cluster.mpr ⟨hx, hu.1.1.1⟩, y, DAG.mem_cluster.mpr ⟨hy, hu.1.1.2⟩,
      hUMC hx hy hu⟩

end FigureTwoClasses

section FigureTwoExamples

private lemma mkListDAG_isLevelOne_of_unique_hybrid {vl : List ℕ} {el : List (ℕ × ℕ)} {hV} {hE}
    (hNet : (mkListDAG vl el hV hE).IsNetwork) (h₀ : ℕ)
    (hOnly : ∀ v ∈ vl, 2 ≤ listInDeg vl el v → v = h₀) :
    (mkListDAG vl el hV hE).IsLevelOne :=
  DAG.isLevelOne_of_subsingleton_hybrids hNet fun h₁ h₂ hHyb₁ hHyb₂ ↦ by
    have h1 : h₁ = h₀ := hOnly h₁ (List.mem_toFinset.mp hHyb₁.1)
      (by rw [← mkListDAG_indeg_eq vl el hV hE]; exact hHyb₁.2)
    have h2 : h₂ = h₀ := hOnly h₂ (List.mem_toFinset.mp hHyb₂.1)
      (by rw [← mkListDAG_indeg_eq vl el hV hE]; exact hHyb₂.2)
    exact h1.trans h2.symm

/-! ### 2. Exact Box 1 Drawing in `encoding-figs/class_inclusions.pdf` -/

/-- Exact 9-vertex network drawn inside the `"shortcut-free, 2-lca-relevant DAGs"` box of
Figure 2 (`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on 5 leaves
$X = \{4, 5, 6, 7, 8\}$: `0 → 1, 2, 3; 1 → 4, 5, 6; 2 → 5, 6, 7; 3 → 7, 8`. -/
def fig2SF2LCARelBox : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5, 6, 7, 8]
    [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8)]
    (by decide) (by decide)

/-- The 9-vertex graph `fig2SF2LCARelBox` drawn in Figure 2 belongs to `ClassSF2LCARel` and lies
outside both `ClassRegularBinaryClusters` (`¬ HasTwoLCAProperty`) and `ClassStrongNormal`
(`¬ IsTreeChild`, hence not normal). -/
theorem fig2_sf2lcaRelBox_witness :
    fig2SF2LCARelBox ∈ ClassSF2LCARel {4, 5, 6, 7, 8} ∧
      fig2SF2LCARelBox ∉ ClassRegularBinaryClusters {4, 5, 6, 7, 8} ∧
      fig2SF2LCARelBox ∉ ClassStrongNormal {4, 5, 6, 7, 8} := by
  have hSetEq : ([4, 5, 6, 7, 8] : List ℕ).toFinset = {4, 5, 6, 7, 8} := by decide
  have hL : fig2SF2LCARelBox.leaves = [4, 5, 6, 7, 8].toFinset := by
    rw [fig2SF2LCARelBox, mkListDAG_leaves_eq]; decide
  have hSF : fig2SF2LCARelBox.IsShortcutFree := by
    rw [fig2SF2LCARelBox, mkListDAG_isShortcutFree_iff 9 (by decide)]; decide
  have h2Rel : fig2SF2LCARelBox.IsTwoLCARelevant := by
    rw [fig2SF2LCARelBox, mkListDAG_isTwoLCARelevant_iff 9 (by decide) hL]; decide
  have hNot2Prop : ¬ fig2SF2LCARelBox.HasTwoLCAProperty := by
    rw [fig2SF2LCARelBox, mkListDAG_hasTwoLCAProperty_iff 9 (by decide) hL]; decide
  have hNotTC : ¬ fig2SF2LCARelBox.IsTreeChild := by
    rw [fig2SF2LCARelBox, mkListDAG_isTreeChild_iff]; decide
  refine ⟨⟨hL.trans hSetEq, hSF, h2Rel⟩, ?_, fun h ↦ hNotTC h.2.2.2.1⟩
  rintro ⟨_, hNet, hReg, hBin⟩
  exact hNot2Prop
    (hReg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin).2

/-! ### 3. Representatives for All 12 Boxes & Strictness (`⊂`) of All 15 Inclusions on
$X = \{7, 8, 9, 10\}$ -/

/-- Representative 7-vertex multi-root DAG on $\{7, 8, 9, 10\}$ for the `"DAGs"` class of Figure 2:
not a network (`roots = {0, 1}`) and not 2-lca-relevant (`outdeg 2 = 1`). -/
def fig2DAGExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 7, 8, 9, 10]
    [(0, 7), (0, 2), (1, 2), (1, 8), (1, 10), (2, 9)] (by decide) (by decide)

/-- Representative 7-vertex multi-root DAG on $\{7, 8, 9, 10\}$ for `"shortcut-free,
2-lca-relevant DAGs"` (`ClassSF2LCARel {7, 8, 9, 10}`): shortcut-free and 2-lca-relevant, with
two roots (`¬ IsNetwork`). -/
def fig2SF2LCARelExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 7, 8, 9, 10]
    [(0, 7), (0, 2), (1, 2), (1, 8), (2, 9), (2, 10)] (by decide) (by decide)

/-- Exact 8-vertex network drawn in the `"normal networks"` box of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 2; 1 → 7, 3, 9; 2 → 3, 9, 10; 3 → 8`; normal, neither strong-phylogenetic (`outdeg 3 = 1`)
nor separated (`indeg 9 = 2`, `outdeg 9 = 0`). -/
def fig2NormalExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9, 10]
    [(0, 1), (0, 2), (1, 7), (1, 3), (1, 9), (2, 3), (2, 9), (2, 10), (3, 8)]
    (by decide) (by decide)

/-- Exact 8-vertex regular network drawn in the `"regular networks with binary clustering
systems"` box of Figure 2 (`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on
$\{7, 8, 9, 10\}$: `0 → 1, 2, 3, 10; 1 → 7, 8; 2 → 7, 9; 3 → 8, 9`; binary clustering system, not
a weak hierarchy. -/
def fig2RegBinExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9, 10]
    [(0, 1), (0, 2), (0, 3), (0, 10), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9)]
    (by decide) (by decide)

/-- Exact 7-vertex network drawn in the `"strong-phylogenetic normal networks"` box of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 2; 1 → 7, 8, 9; 2 → 8, 9, 10`; strong-phylogenetic and normal, not level-1
(`¬ HasTwoLCAProperty` on `{8, 9}`). -/
def fig2StrongNormalExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 7, 8, 9, 10]
    [(0, 1), (0, 2), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (2, 10)] (by decide) (by decide)

/-- Exact 9-vertex separated phylogenetic normal network drawn in the `"separated, phylogenetic
normal networks"` box of Figure 2 (`\label{fig:class-inclusions}`,
`encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 2; 1 → 7, 3, 4; 2 → 3, 4, 10; 3 → 8; 4 → 9`; separated, phylogenetic, and normal, neither
binary (`outdeg 1 = 3`) nor level-1 (`¬ HasTwoLCAProperty` on `{8, 9}`). -/
def fig2SepNormalExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 7, 8, 9, 10]
    [(0, 1), (0, 2), (1, 7), (1, 3), (1, 4), (2, 3), (2, 4), (2, 10), (3, 8), (4, 9)]
    (by decide) (by decide)

/-- Exact 8-vertex regular network drawn in the `"regular networks whose clustering systems are
closed weak hierarchies"` box of Figure 2 (`\label{fig:class-inclusions}`,
`encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 2, 3; 1 → 7, 8; 2 → 8, 9; 3 → 9, 10`, realizing the closed weak hierarchy
$\{\{7, 8, 9, 10\}, \{7, 8\}, \{8, 9\}, \{9, 10\}, \{7\}, \{8\}, \{9\}, \{10\}\}$, while
`{0, 1, 2, 3, 8, 9}` is a biconnected set containing two hybrids `8` and `9` (hence not level-1). -/
def fig2ClosedWHExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9, 10]
    [(0, 1), (0, 2), (0, 3), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (3, 10)]
    (by decide) (by decide)

/-- Exact 8-vertex network drawn in the `"separated, phylogenetic, shortcut-free level-1 networks"`
box of Figure 2 (`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on
$\{7, 8, 9, 10\}$: `0 → 1, 2, 10; 1 → 7, 3; 2 → 3, 9; 3 → 8`; separated, phylogenetic,
shortcut-free, and level-1 (unique hybrid `3`), neither a tree (`indeg 3 = 2`) nor binary
(`outdeg 0 = 3`). -/
def fig2SepLevelOneExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9, 10]
    [(0, 1), (0, 2), (0, 10), (1, 7), (1, 3), (2, 3), (2, 9), (3, 8)] (by decide) (by decide)

/-- Exact 8-vertex network drawn in the `"regular level-1 networks"` box of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 10; 1 → 2, 3; 2 → 7, 8; 3 → 8, 9`; regular and level-1 (unique hybrid `8`), not a tree
(`indeg 8 = 2`). -/
def fig2RegLevelOneExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 7, 8, 9, 10]
    [(0, 1), (0, 10), (1, 2), (1, 3), (2, 7), (2, 8), (3, 8), (3, 9)] (by decide) (by decide)

/-- Exact 9-vertex network drawn in the `"shortcut-free binary level-1 networks"` box of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 10; 1 → 2, 3; 2 → 7, 4; 3 → 4, 9; 4 → 8`; shortcut-free, binary, and level-1 (unique
hybrid `4`), not a tree (`indeg 4 = 2`). -/
def fig2BinLevelOneExample : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 7, 8, 9, 10]
    [(0, 1), (0, 10), (1, 2), (1, 3), (2, 7), (2, 4), (3, 4), (3, 9), (4, 8)]
    (by decide) (by decide)

/-- Exact 6-vertex multifurcating tree drawn in the `"phylogenetic trees"` box of Figure 2
(`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on $\{7, 8, 9, 10\}$:
`0 → 1, 10; 1 → 7, 8, 9`; phylogenetic tree, not binary (`outdeg 1 = 3`). -/
def fig2TreeExample : DAG ℕ :=
  mkListDAG [0, 1, 7, 8, 9, 10]
    [(0, 1), (0, 10), (1, 7), (1, 8), (1, 9)] (by decide) (by decide)

private inductive IsUndirChain {V : Type*} (G : DAG V) (B : Finset V) : V → List V → Prop
  | single {a : V} (ha : a ∈ B) : IsUndirChain G B a [a]
  | cons {a b : V} {l : List V} (ha : a ∈ B) (hab : (a, b) ∈ G.E ∨ (b, a) ∈ G.E)
      (hl : IsUndirChain G B b l) : IsUndirChain G B a (a :: l)

private lemma IsUndirChain.head_mem {V : Type*} {G : DAG V} {B : Finset V} {a : V} {l : List V}
    (h : IsUndirChain G B a l) : a ∈ B := by
  cases h <;> assumption

private lemma IsUndirChain.conn_of_mem {V : Type*} {G : DAG V} {B : Finset V} {a : V} {l : List V}
    (h : IsUndirChain G B a l) : ∀ x ∈ l, G.UndirConn B a x := by
  induction h with
  | single _ =>
    intro x hx; rw [List.mem_singleton.mp hx]; exact DAG.UndirConn.refl _
  | @cons a b l ha hab hl ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxl
    · exact DAG.UndirConn.refl x
    · exact (ReflTransGen.single ⟨ha, hl.head_mem, hab⟩).trans (ih x hxl)

private lemma isUndirectedConnected_of_chain {V : Type*} {G : DAG V} {B : Finset V}
    (hBV : B ⊆ G.V) {a : V} {l : List V} (hc : IsUndirChain G B a l)
    (hcov : ∀ x ∈ B, x ∈ l) : G.IsUndirectedConnected B :=
  ⟨hBV, ⟨a, hc.head_mem⟩, fun u hu v hv ↦
    (hc.conn_of_mem u (hcov u hu)).symm.trans (hc.conn_of_mem v (hcov v hv))⟩

private def closedWHClusterMap : ℕ → Finset ℕ
  | 0 => {7, 8, 9, 10}
  | 1 => {7, 8}
  | 2 => {8, 9}
  | 3 => {9, 10}
  | 7 => {7}
  | 8 => {8}
  | 9 => {9}
  | 10 => {10}
  | _ => ∅

private lemma fig2ClosedWHExample_clusters_eq
    (hL : fig2ClosedWHExample.leaves = [7, 8, 9, 10].toFinset) :
    fig2ClosedWHExample.clusters =
      ([0, 1, 2, 3, 7, 8, 9, 10].map closedWHClusterMap).toFinset := by
  have hSub : ∀ w ∈ [0, 1, 2, 3, 7, 8, 9, 10],
      closedWHClusterMap w ⊆ [7, 8, 9, 10].toFinset := by decide
  have hIff : ∀ w ∈ [0, 1, 2, 3, 7, 8, 9, 10], ∀ x ∈ [7, 8, 9, 10],
      ((x ∈ [7, 8, 9, 10] ∧ x ∈ [0, 1, 2, 3, 7, 8, 9, 10] ∧ w ∈ [0, 1, 2, 3, 7, 8, 9, 10] ∧
          listReach [(0, 1), (0, 2), (0, 3), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (3, 10)]
            11 w x = true) ↔
        x ∈ closedWHClusterMap w) := by decide
  have hCl : ∀ u ∈ [0, 1, 2, 3, 7, 8, 9, 10],
      fig2ClosedWHExample.cluster u = closedWHClusterMap u := by
    intro u hu; ext x
    rw [DAG.mem_cluster, hL, List.mem_toFinset, fig2ClosedWHExample,
      mkListDAG_anc_iff_listReach 11 (by decide)]
    by_cases hx : x ∈ [7, 8, 9, 10]
    · exact hIff u hu x hx
    · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx (List.mem_toFinset.mp (hSub u hu h))).elim⟩
  ext C
  simp only [DAG.mem_clusters, fig2ClosedWHExample, mkListDAG_V, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (hCl u hu).symm.trans hCu⟩,
    fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (hCl u hu).trans hCu⟩⟩

private lemma fig2ClosedWHExample_not_isLevelOne : ¬ fig2ClosedWHExample.IsLevelOne := by
  intro hL1
  let B : Finset ℕ := {0, 1, 2, 3, 8, 9}
  have hBV : B ⊆ fig2ClosedWHExample.V := by rw [fig2ClosedWHExample, mkListDAG_V]; decide
  have he01 : (0, 1) ∈ fig2ClosedWHExample.E ∨ (1, 0) ∈ fig2ClosedWHExample.E :=
    Or.inl (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he18 : (1, 8) ∈ fig2ClosedWHExample.E ∨ (8, 1) ∈ fig2ClosedWHExample.E :=
    Or.inl (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he82 : (8, 2) ∈ fig2ClosedWHExample.E ∨ (2, 8) ∈ fig2ClosedWHExample.E :=
    Or.inr (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he29 : (2, 9) ∈ fig2ClosedWHExample.E ∨ (9, 2) ∈ fig2ClosedWHExample.E :=
    Or.inl (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he93 : (9, 3) ∈ fig2ClosedWHExample.E ∨ (3, 9) ∈ fig2ClosedWHExample.E :=
    Or.inr (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he30 : (3, 0) ∈ fig2ClosedWHExample.E ∨ (0, 3) ∈ fig2ClosedWHExample.E :=
    Or.inr (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he02 : (0, 2) ∈ fig2ClosedWHExample.E ∨ (2, 0) ∈ fig2ClosedWHExample.E :=
    Or.inl (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have he20 : (2, 0) ∈ fig2ClosedWHExample.E ∨ (0, 2) ∈ fig2ClosedWHExample.E :=
    Or.inr (by rw [fig2ClosedWHExample, mkListDAG_E]; decide)
  have hBic : fig2ClosedWHExample.IsBiconnectedSet B := by
    refine ⟨isUndirectedConnected_of_chain hBV
      (.cons (by decide) he01 (.cons (by decide) he18 (.cons (by decide) he82
        (.cons (by decide) he29 (.cons (by decide) he93 (.single (by decide)))))))
      (by decide), fun w hw _ ↦ ?_⟩
    have hw' : w = 0 ∨ w = 1 ∨ w = 8 ∨ w = 2 ∨ w = 9 ∨ w = 3 := by revert w hw; decide
    have hErV : B.erase w ⊆ fig2ClosedWHExample.V := (erase_subset w B).trans hBV
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he18 (.cons (by decide) he82
          (.cons (by decide) he29 (.cons (by decide) he93 (.single (by decide)))))) (by decide)
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he82 (.cons (by decide) he20
          (.cons (by decide) he02 (.cons (by decide) he29
            (.cons (by decide) he93 (.cons (by decide) he30 (.single (by decide)))))))) (by decide)
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he29 (.cons (by decide) he93
          (.cons (by decide) he30 (.cons (by decide) he01 (.single (by decide)))))) (by decide)
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he93 (.cons (by decide) he30
          (.cons (by decide) he01 (.cons (by decide) he18 (.single (by decide)))))) (by decide)
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he30 (.cons (by decide) he01
          (.cons (by decide) he18 (.cons (by decide) he82 (.single (by decide)))))) (by decide)
    · exact isUndirectedConnected_of_chain hErV
        (.cons (by decide) he01 (.cons (by decide) he18
          (.cons (by decide) he82 (.cons (by decide) he29 (.single (by decide)))))) (by decide)
  have hstr8 : fig2ClosedWHExample.StrictAnc 8 0 := by
    rw [DAG.strictAnc_iff, fig2ClosedWHExample, mkListDAG_anc_iff_listReach 11 (by decide)]; decide
  have hstr9 : fig2ClosedWHExample.StrictAnc 9 0 := by
    rw [DAG.strictAnc_iff, fig2ClosedWHExample, mkListDAG_anc_iff_listReach 11 (by decide)]; decide
  have hHyb8 : fig2ClosedWHExample.IsHybrid 8 := by
    rw [DAG.isHybrid_iff, fig2ClosedWHExample, mkListDAG_V, mkListDAG_indeg_eq]; decide
  have hHyb9 : fig2ClosedWHExample.IsHybrid 9 := by
    rw [DAG.isHybrid_iff, fig2ClosedWHExample, mkListDAG_V, mkListDAG_indeg_eq]; decide
  have h89 := hL1.eq_of_isBiconnectedSet_of_strictAnc hBic
    (by decide) (by decide) (by decide) hstr8 hstr9 hHyb8 hHyb9
  omega

/-- Representatives for all twelve Figure 2 boxes and strictness (`⊂`) of all 15 solid inclusion
arrows in Figure 2 (`\label{fig:class-inclusions}`, `encoding-figs/class_inclusions.pdf`) on the
shared 4-element leaf set $X = \{7, 8, 9, 10\}$ (plus `fig2StrongNormalExample` from Box 4). -/
theorem fig2_examples_and_strict_inclusions :
    let X : Finset ℕ := {7, 8, 9, 10}
    (fig2DAGExample ∈ ClassDAG X ∧
      fig2DAGExample ∉ ClassSF2LCARel X ∧ fig2DAGExample ∉ ClassNormalNet X) ∧
    (fig2SF2LCARelExample ∈ ClassSF2LCARel X ∧
      fig2SF2LCARelExample ∉ ClassRegularBinaryClusters X ∧
      fig2SF2LCARelExample ∉ ClassStrongNormal X) ∧
    (fig2NormalExample ∈ ClassNormalNet X ∧
      fig2NormalExample ∉ ClassStrongNormal X ∧ fig2NormalExample ∉ ClassSepPhyloNormal X) ∧
    (fig2RegBinExample ∈ ClassRegularBinaryClusters X ∧
      fig2RegBinExample ∉ ClassRegularClosedWH X) ∧
    (fig2StrongNormalExample ∈ ClassStrongNormal X ∧
      fig2StrongNormalExample ∉ ClassRegularLevelOne X) ∧
    (fig2SepNormalExample ∈ ClassSepPhyloNormal X ∧
      fig2SepNormalExample ∉ ClassSepPhyloSFLevelOne X ∧
      fig2SepNormalExample ∉ ClassBinaryNormal X) ∧
    (fig2ClosedWHExample ∈ ClassRegularClosedWH X ∧
      fig2ClosedWHExample ∉ ClassRegularLevelOne X) ∧
    (fig2SepLevelOneExample ∈ ClassSepPhyloSFLevelOne X ∧
      fig2SepLevelOneExample ∉ ClassPhyloTree X ∧
      fig2SepLevelOneExample ∉ ClassSFBinaryLevelOne X) ∧
    (fig6N ∈ ClassBinaryNormal X ∧ fig6N ∉ ClassSFBinaryLevelOne X) ∧
    (fig2RegLevelOneExample ∈ ClassRegularLevelOne X ∧
      fig2RegLevelOneExample ∉ ClassPhyloTree X) ∧
    (fig2BinLevelOneExample ∈ ClassSFBinaryLevelOne X ∧
      fig2BinLevelOneExample ∉ ClassPhyloTree X) ∧
    (fig2TreeExample ∈ ClassPhyloTree X ∧
      fig2TreeExample ∉ ClassSFBinaryLevelOne X) ∧
    (ClassSF2LCARel X ⊂ ClassDAG X ∧
      ClassNormalNet X ⊂ ClassDAG X ∧
      ClassRegularBinaryClusters X ⊂ ClassSF2LCARel X ∧
      ClassStrongNormal X ⊂ ClassSF2LCARel X ∧
      ClassStrongNormal X ⊂ ClassNormalNet X ∧
      ClassSepPhyloNormal X ⊂ ClassNormalNet X ∧
      ClassRegularClosedWH X ⊂ ClassRegularBinaryClusters X ∧
      ClassRegularLevelOne X ⊂ ClassRegularClosedWH X ∧
      ClassRegularLevelOne X ⊂ ClassStrongNormal X ∧
      ClassSepPhyloSFLevelOne X ⊂ ClassSepPhyloNormal X ∧
      ClassBinaryNormal X ⊂ ClassSepPhyloNormal X ∧
      ClassPhyloTree X ⊂ ClassRegularLevelOne X ∧
      ClassPhyloTree X ⊂ ClassSepPhyloSFLevelOne X ∧
      ClassSFBinaryLevelOne X ⊂ ClassSepPhyloSFLevelOne X ∧
      ClassSFBinaryLevelOne X ⊂ ClassBinaryNormal X) := by
  intro X
  have hSetEq : ([7, 8, 9, 10] : List ℕ).toFinset = X := by decide
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hI10, hI11, hI12, hI13, hI14, hI15⟩ :=
    fig2_class_inclusions X
  obtain ⟨h6L, _, h6Net, h6Bin, _, _, h6Norm, _, h6Not2, _, _, _, _, _, _, _, _⟩ :=
    fig6_binNormal_not_twoLCAProperty
  -- 1. fig2DAGExample
  have hDAGL : fig2DAGExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2DAGExample, mkListDAG_leaves_eq]; decide
  have hDAGIn : fig2DAGExample ∈ ClassDAG X := hDAGL.trans hSetEq
  have hDAGNot2Rel : ¬ fig2DAGExample.IsTwoLCARelevant := by
    rw [fig2DAGExample, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hDAGL]; decide
  have hDAGNotNet : ¬ fig2DAGExample.IsNetwork := by
    rw [fig2DAGExample, mkListDAG_isNetwork_iff]; decide
  -- 2. fig2SF2LCARelExample
  have hSFL : fig2SF2LCARelExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2SF2LCARelExample, mkListDAG_leaves_eq]; decide
  have hSFIn : fig2SF2LCARelExample ∈ ClassSF2LCARel X :=
    ⟨hSFL.trans hSetEq,
      by rw [fig2SF2LCARelExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide,
      by rw [fig2SF2LCARelExample, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hSFL]; decide⟩
  have hSFNotNet : ¬ fig2SF2LCARelExample.IsNetwork := by
    rw [fig2SF2LCARelExample, mkListDAG_isNetwork_iff]; decide
  -- 3. fig2NormalExample (Box 2)
  have hNormL : fig2NormalExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2NormalExample, mkListDAG_leaves_eq]; decide
  have hNormIn : fig2NormalExample ∈ ClassNormalNet X :=
    ⟨hNormL.trans hSetEq,
      by rw [fig2NormalExample, mkListDAG_isNetwork_iff]; decide,
      ⟨by rw [fig2NormalExample, mkListDAG_isTreeChild_iff]; decide,
       by rw [fig2NormalExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide⟩⟩
  have hNormNotSP : ¬ fig2NormalExample.IsStrongPhylogenetic := by
    rw [fig2NormalExample, mkListDAG_isStrongPhylogenetic_iff]; decide
  have hNormNotSep : ¬ fig2NormalExample.IsSeparated := by
    rw [fig2NormalExample, mkListDAG_isSeparated_iff]; decide
  -- 4. fig2RegBinExample (Box 3)
  have hRBL : fig2RegBinExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2RegBinExample, mkListDAG_leaves_eq]; decide
  have hRBNet : fig2RegBinExample.IsNetwork := by
    rw [fig2RegBinExample, mkListDAG_isNetwork_iff]; decide
  have hRBSF : fig2RegBinExample.IsShortcutFree := by
    rw [fig2RegBinExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide
  have hRB2Rel : fig2RegBinExample.IsTwoLCARelevant := by
    rw [fig2RegBinExample, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hRBL]; decide
  have hRB2Prop : fig2RegBinExample.HasTwoLCAProperty := by
    rw [fig2RegBinExample, mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hRBL]; decide
  have hRBReg : fig2RegBinExample.IsRegular :=
    fig2RegBinExample.isRegular_of_isShortcutFree_of_isTwoLCARelevant hRBSF hRB2Rel
  have hRBIn : fig2RegBinExample ∈ ClassRegularBinaryClusters X :=
    ⟨hRBL.trans hSetEq, hRBNet, hRBReg,
      hRBReg.isBinaryClusterFamily_of_isTwoLCARelevant_of_hasTwoLCAProperty hRBNet hRB2Rel hRB2Prop⟩
  have hRBNotWH : fig2RegBinExample ∉ ClassRegularClosedWH X := by
    rintro ⟨_, _, _, _, _, hRBWH⟩
    have hCl : ∀ u ∈ [0, 1, 2, 3, 7, 8, 9, 10],
        fig2RegBinExample.cluster u =
          ([7, 8, 9, 10].filter fun x ↦
            listReach
              [(0, 1), (0, 2), (0, 3), (0, 10), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9)]
              11 u x).toFinset := by
      intro u hu; ext x
      rw [DAG.mem_cluster, hRBL, List.mem_toFinset, List.mem_toFinset, List.mem_filter,
        fig2RegBinExample, mkListDAG_anc_iff_listReach 11 (by decide)]
      by_cases hx : x ∈ [7, 8, 9, 10]
      · have hxV : x ∈ [0, 1, 2, 3, 7, 8, 9, 10] := by revert x hx; decide
        simp [hx, hxV, hu]
      · simp [hx]
    have h1m : fig2RegBinExample.cluster 1 ∈ fig2RegBinExample.clusters :=
      DAG.mem_clusters.mpr ⟨1, by rw [fig2RegBinExample, mkListDAG_V]; decide, rfl⟩
    have h2m : fig2RegBinExample.cluster 2 ∈ fig2RegBinExample.clusters :=
      DAG.mem_clusters.mpr ⟨2, by rw [fig2RegBinExample, mkListDAG_V]; decide, rfl⟩
    have h3m : fig2RegBinExample.cluster 3 ∈ fig2RegBinExample.clusters :=
      DAG.mem_clusters.mpr ⟨3, by rw [fig2RegBinExample, mkListDAG_V]; decide, rfl⟩
    have hfalse := hRBWH _ h1m _ h2m _ h3m
    rw [hCl 1 (by decide), hCl 2 (by decide), hCl 3 (by decide)] at hfalse
    revert hfalse; decide
  -- 5. fig2StrongNormalExample (Box 4)
  have hStNL : fig2StrongNormalExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2StrongNormalExample, mkListDAG_leaves_eq]; decide
  have hStNIn : fig2StrongNormalExample ∈ ClassStrongNormal X :=
    ⟨hStNL.trans hSetEq,
      by rw [fig2StrongNormalExample, mkListDAG_isNetwork_iff]; decide,
      by rw [fig2StrongNormalExample, mkListDAG_isStrongPhylogenetic_iff]; decide,
      ⟨by rw [fig2StrongNormalExample, mkListDAG_isTreeChild_iff]; decide,
       by rw [fig2StrongNormalExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide⟩⟩
  have hStNNot2 : ¬ fig2StrongNormalExample.HasTwoLCAProperty := by
    rw [fig2StrongNormalExample, mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hStNL]; decide
  have hStNNotL1 : fig2StrongNormalExample ∉ ClassRegularLevelOne X :=
    fun h ↦ hStNNot2 h.2.2.hasTwoLCAProperty
  -- 6. fig2SepNormalExample (Box 5)
  have hSNL : fig2SepNormalExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2SepNormalExample, mkListDAG_leaves_eq]; decide
  have hSNIn : fig2SepNormalExample ∈ ClassSepPhyloNormal X :=
    ⟨hSNL.trans hSetEq,
      by rw [fig2SepNormalExample, mkListDAG_isNetwork_iff]; decide,
      by rw [fig2SepNormalExample, mkListDAG_isSeparated_iff]; decide,
      by rw [fig2SepNormalExample, mkListDAG_isPhylogenetic_iff]; decide,
      ⟨by rw [fig2SepNormalExample, mkListDAG_isTreeChild_iff]; decide,
       by rw [fig2SepNormalExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide⟩⟩
  have hSNNot2 : ¬ fig2SepNormalExample.HasTwoLCAProperty := by
    rw [fig2SepNormalExample, mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hSNL]; decide
  have hSNNotBin : ¬ fig2SepNormalExample.IsBinary := by
    rw [fig2SepNormalExample, mkListDAG_isBinary_iff]; decide
  have hSNNotSepL1 : fig2SepNormalExample ∉ ClassSepPhyloSFLevelOne X :=
    fun h ↦ hSNNot2 h.2.2.2.2.2.hasTwoLCAProperty
  have hSNNotBinNorm : fig2SepNormalExample ∉ ClassBinaryNormal X := fun h ↦ hSNNotBin h.2.2.1
  -- 7. fig2ClosedWHExample (Box 6)
  have hWHL : fig2ClosedWHExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2ClosedWHExample, mkListDAG_leaves_eq]; decide
  have hWHNet : fig2ClosedWHExample.IsNetwork := by
    rw [fig2ClosedWHExample, mkListDAG_isNetwork_iff]; decide
  have hWHSF : fig2ClosedWHExample.IsShortcutFree := by
    rw [fig2ClosedWHExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide
  have hWH2Rel : fig2ClosedWHExample.IsTwoLCARelevant := by
    rw [fig2ClosedWHExample, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hWHL]; decide
  have hWHReg : fig2ClosedWHExample.IsRegular :=
    fig2ClosedWHExample.isRegular_of_isShortcutFree_of_isTwoLCARelevant hWHSF hWH2Rel
  have hWHClEq := fig2ClosedWHExample_clusters_eq hWHL
  have hWHClosed :
      IsClosedClusterFamily fig2ClosedWHExample.leaves fig2ClosedWHExample.clusters := by
    refine ⟨hWHNet.isClusterFamily_clusters, ?_⟩
    rw [hWHClEq]
    have hCheck : ∀ u ∈ [0, 1, 2, 3, 7, 8, 9, 10], ∀ v ∈ [0, 1, 2, 3, 7, 8, 9, 10],
        (closedWHClusterMap u ∩ closedWHClusterMap v).Nonempty →
        ∃ w ∈ [0, 1, 2, 3, 7, 8, 9, 10],
          closedWHClusterMap w = closedWHClusterMap u ∩ closedWHClusterMap v := by decide
    intro A hA B hB hne
    simp only [List.mem_toFinset, List.mem_map] at hA hB ⊢
    rcases hA with ⟨u, hu, rfl⟩
    rcases hB with ⟨v, hv, rfl⟩
    exact hCheck u hu v hv hne
  have hWH : IsWeakHierarchy fig2ClosedWHExample.leaves fig2ClosedWHExample.clusters := by
    refine ⟨hWHNet.isClusterFamily_clusters, ?_⟩
    rw [hWHClEq]
    have hCheck : ∀ a ∈ [0, 1, 2, 3, 7, 8, 9, 10], ∀ b ∈ [0, 1, 2, 3, 7, 8, 9, 10],
        ∀ c ∈ [0, 1, 2, 3, 7, 8, 9, 10],
        closedWHClusterMap a ∩ closedWHClusterMap b ∩ closedWHClusterMap c ∈
          ({closedWHClusterMap a ∩ closedWHClusterMap b,
            closedWHClusterMap a ∩ closedWHClusterMap c,
            closedWHClusterMap b ∩ closedWHClusterMap c} : Finset (Finset ℕ)) := by decide
    intro A hA B hB C hC
    simp only [List.mem_toFinset, List.mem_map] at hA hB hC
    rcases hA with ⟨a, ha, rfl⟩
    rcases hB with ⟨b, hb, rfl⟩
    rcases hC with ⟨c, hc, rfl⟩
    have hm := hCheck a ha b hb c hc
    simpa only [mem_insert, mem_singleton] using hm
  have hWHIn : fig2ClosedWHExample ∈ ClassRegularClosedWH X :=
    ⟨hWHL.trans hSetEq, hWHNet, hWHReg, hWHClosed, hWH⟩
  have hWHNotL1 : fig2ClosedWHExample ∉ ClassRegularLevelOne X :=
    fun h ↦ fig2ClosedWHExample_not_isLevelOne h.2.2
  -- 8. fig2SepLevelOneExample (Box 7)
  have hSLL : fig2SepLevelOneExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2SepLevelOneExample, mkListDAG_leaves_eq]; decide
  have hSLNet : fig2SepLevelOneExample.IsNetwork := by
    rw [fig2SepLevelOneExample, mkListDAG_isNetwork_iff]; decide
  have hSLL1 : fig2SepLevelOneExample.IsLevelOne := by
    rw [fig2SepLevelOneExample]; exact mkListDAG_isLevelOne_of_unique_hybrid hSLNet 3 (by decide)
  have hSLIn : fig2SepLevelOneExample ∈ ClassSepPhyloSFLevelOne X :=
    ⟨hSLL.trans hSetEq, hSLNet,
      by rw [fig2SepLevelOneExample, mkListDAG_isSeparated_iff]; decide,
      by rw [fig2SepLevelOneExample, mkListDAG_isPhylogenetic_iff]; decide,
      by rw [fig2SepLevelOneExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide,
      hSLL1⟩
  have hSLNotTree : ¬ fig2SepLevelOneExample.IsTree := by
    rw [fig2SepLevelOneExample, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide
  have hSLNotBin : ¬ fig2SepLevelOneExample.IsBinary := by
    rw [fig2SepLevelOneExample, mkListDAG_isBinary_iff]; decide
  -- 9. fig6N (Box 8: binary normal)
  have h6In : fig6N ∈ ClassBinaryNormal X := ⟨h6L, h6Net, h6Bin, h6Norm⟩
  have h6NotBinL1 : fig6N ∉ ClassSFBinaryLevelOne X := fun h ↦ h6Not2 h.2.2.2.2.hasTwoLCAProperty
  -- 10. fig2RegLevelOneExample (Box 9)
  have hRLL : fig2RegLevelOneExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2RegLevelOneExample, mkListDAG_leaves_eq]; decide
  have hRLNet : fig2RegLevelOneExample.IsNetwork := by
    rw [fig2RegLevelOneExample, mkListDAG_isNetwork_iff]; decide
  have hRLSF : fig2RegLevelOneExample.IsShortcutFree := by
    rw [fig2RegLevelOneExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide
  have hRL2Rel : fig2RegLevelOneExample.IsTwoLCARelevant := by
    rw [fig2RegLevelOneExample, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hRLL]; decide
  have hRLL1 : fig2RegLevelOneExample.IsLevelOne := by
    rw [fig2RegLevelOneExample]; exact mkListDAG_isLevelOne_of_unique_hybrid hRLNet 8 (by decide)
  have hRLIn : fig2RegLevelOneExample ∈ ClassRegularLevelOne X :=
    ⟨hRLL.trans hSetEq,
      fig2RegLevelOneExample.isRegular_of_isShortcutFree_of_isTwoLCARelevant hRLSF hRL2Rel,
      hRLL1⟩
  have hRLNotTree : ¬ fig2RegLevelOneExample.IsTree := by
    rw [fig2RegLevelOneExample, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide
  -- 11. fig2BinLevelOneExample (Box 10)
  have hBLL : fig2BinLevelOneExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2BinLevelOneExample, mkListDAG_leaves_eq]; decide
  have hBLNet : fig2BinLevelOneExample.IsNetwork := by
    rw [fig2BinLevelOneExample, mkListDAG_isNetwork_iff]; decide
  have hBLL1 : fig2BinLevelOneExample.IsLevelOne := by
    rw [fig2BinLevelOneExample]; exact mkListDAG_isLevelOne_of_unique_hybrid hBLNet 4 (by decide)
  have hBLIn : fig2BinLevelOneExample ∈ ClassSFBinaryLevelOne X :=
    ⟨hBLL.trans hSetEq, hBLNet,
      by rw [fig2BinLevelOneExample, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide,
      by rw [fig2BinLevelOneExample, mkListDAG_isBinary_iff]; decide,
      hBLL1⟩
  have hBLNotTree : ¬ fig2BinLevelOneExample.IsTree := by
    rw [fig2BinLevelOneExample, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide
  -- 12. fig2TreeExample (Box 11)
  have hTrL : fig2TreeExample.leaves = [7, 8, 9, 10].toFinset := by
    rw [fig2TreeExample, mkListDAG_leaves_eq]; decide
  have hTrIn : fig2TreeExample ∈ ClassPhyloTree X :=
    ⟨hTrL.trans hSetEq,
      by rw [fig2TreeExample, mkListDAG_isTree_iff, mkListDAG_isNetwork_iff]; decide,
      by rw [fig2TreeExample, mkListDAG_isPhylogenetic_iff]; decide⟩
  have hTrNotBin : ¬ fig2TreeExample.IsBinary := by
    rw [fig2TreeExample, mkListDAG_isBinary_iff]; decide
  -- Assemble memberships, non-memberships, and all 15 strict subset proofs
  have hDAGNotSF : fig2DAGExample ∉ ClassSF2LCARel X := fun h ↦ hDAGNot2Rel h.2.2
  have hDAGNotNorm : fig2DAGExample ∉ ClassNormalNet X := fun h ↦ hDAGNotNet h.2.1
  have hSFNotRB : fig2SF2LCARelExample ∉ ClassRegularBinaryClusters X := fun h ↦ hSFNotNet h.2.1
  have hSFNotSN : fig2SF2LCARelExample ∉ ClassStrongNormal X := fun h ↦ hSFNotNet h.2.1
  have hNormNotSN : fig2NormalExample ∉ ClassStrongNormal X := fun h ↦ hNormNotSP h.2.2.1
  have hNormNotSepN : fig2NormalExample ∉ ClassSepPhyloNormal X := fun h ↦ hNormNotSep h.2.2.1
  have hSLNotTr : fig2SepLevelOneExample ∉ ClassPhyloTree X := fun h ↦ hSLNotTree h.2.1
  have hSLNotBL : fig2SepLevelOneExample ∉ ClassSFBinaryLevelOne X := fun h ↦ hSLNotBin h.2.2.2.1
  have hRLNotTr : fig2RegLevelOneExample ∉ ClassPhyloTree X := fun h ↦ hRLNotTree h.2.1
  have hBLNotTr : fig2BinLevelOneExample ∉ ClassPhyloTree X := fun h ↦ hBLNotTree h.2.1
  have hTrNotBL : fig2TreeExample ∉ ClassSFBinaryLevelOne X := fun h ↦ hTrNotBin h.2.2.2.1
  exact ⟨⟨hDAGIn, hDAGNotSF, hDAGNotNorm⟩,
    ⟨hSFIn, hSFNotRB, hSFNotSN⟩,
    ⟨hNormIn, hNormNotSN, hNormNotSepN⟩,
    ⟨hRBIn, hRBNotWH⟩,
    ⟨hStNIn, hStNNotL1⟩,
    ⟨hSNIn, hSNNotSepL1, hSNNotBinNorm⟩,
    ⟨hWHIn, hWHNotL1⟩,
    ⟨hSLIn, hSLNotTr, hSLNotBL⟩,
    ⟨h6In, h6NotBinL1⟩,
    ⟨hRLIn, hRLNotTr⟩,
    ⟨hBLIn, hBLNotTr⟩,
    ⟨hTrIn, hTrNotBL⟩,
    ⟨Set.ssubset_iff_subset_ne.mpr ⟨hI1, fun h ↦ hDAGNotSF (h ▸ hDAGIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI2, fun h ↦ hDAGNotNorm (h ▸ hDAGIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI3, fun h ↦ hSFNotRB (h ▸ hSFIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI4, fun h ↦ hSFNotSN (h ▸ hSFIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI5, fun h ↦ hNormNotSN (h ▸ hNormIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI6, fun h ↦ hNormNotSepN (h ▸ hNormIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI7, fun h ↦ hRBNotWH (h ▸ hRBIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI8, fun h ↦ hWHNotL1 (h ▸ hWHIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI9, fun h ↦ hStNNotL1 (h ▸ hStNIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI10, fun h ↦ hSNNotSepL1 (h ▸ hSNIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI11, fun h ↦ hSNNotBinNorm (h ▸ hSNIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI12, fun h ↦ hRLNotTr (h ▸ hRLIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI13, fun h ↦ hSLNotTr (h ▸ hSLIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI14, fun h ↦ hSLNotBL (h ▸ hSLIn)⟩,
     Set.ssubset_iff_subset_ne.mpr ⟨hI15, fun h ↦ h6NotBinL1 (h ▸ h6In)⟩⟩⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Across All Ten Theorem 7.7 Classes & Figure 2 -/

/-- Non-degenerate multi-leaf witnesses confirming that all ten network and DAG classes in
`\label{thm:classes-poly-recover-from-rel3}` and all twelve classes in Figure 2 are inhabited on
genuine reticulation networks and phylogenetic
trees:
- `fig1G1` inhabits `ClassPhyloTree {7, 8, 9}` (Class 4).
- `fig4N` (3-leaf reticulation network with hybrid vertex `5`) inhabits
  `ClassRegularLevelOne {4, 5, 6}` (Class 3), `ClassStrongNormal2LCA {4, 5, 6}` (Class 2),
  `ClassSF2LCARel2LCA {4, 5, 6}` (Class 1), `ClassRegularClosedWH {4, 5, 6}` (Class 6), and
  `ClassRegularBinaryClusters {4, 5, 6}` (Class 5), while `¬ fig4N.IsTree`.
- `fig4N'` (3-leaf binary reticulation network with hybrid vertex `3`) inhabits
  `ClassSFBinaryLevelOne {4, 5, 6}` (Class 10), `ClassSepPhyloSFLevelOne {4, 5, 6}` (Class 9),
  `ClassBinaryNormal2LCA {4, 5, 6}` (Class 8), and `ClassSepPhyloNormal2LCA {4, 5, 6}` (Class 7),
  while `¬ fig4N'.IsTree`.
- `fig2ClosedWHExample`, `fig2RegBinExample`, `fig2SepNormalExample`, `fig2StrongNormalExample`,
  `fig6N`, and `fig6N'` witness strict separations across $\{7, 8, 9, 10\}$. -/
theorem intended_domain_nonvacuity :
    fig1G1 ∈ ClassPhyloTree {7, 8, 9} ∧
      (¬ fig4N.IsTree ∧
        fig4N ∈ ClassRegularLevelOne {4, 5, 6} ∧
        fig4N ∈ ClassStrongNormal2LCA {4, 5, 6} ∧
        fig4N ∈ ClassSF2LCARel2LCA {4, 5, 6} ∧
        fig4N ∈ ClassRegularClosedWH {4, 5, 6} ∧
        fig4N ∈ ClassRegularBinaryClusters {4, 5, 6}) ∧
      (¬ fig4N'.IsTree ∧
        fig4N' ∈ ClassSFBinaryLevelOne {4, 5, 6} ∧
        fig4N' ∈ ClassSepPhyloSFLevelOne {4, 5, 6} ∧
        fig4N' ∈ ClassBinaryNormal2LCA {4, 5, 6} ∧
        fig4N' ∈ ClassSepPhyloNormal2LCA {4, 5, 6}) ∧
      (fig2ClosedWHExample ∈ ClassRegularClosedWH {7, 8, 9, 10} ∧
        fig2ClosedWHExample ∉ ClassRegularLevelOne {7, 8, 9, 10}) ∧
      (fig2RegBinExample ∈ ClassRegularBinaryClusters {7, 8, 9, 10} ∧
        fig2RegBinExample ∉ ClassRegularClosedWH {7, 8, 9, 10}) ∧
      (fig2SepNormalExample ∈ ClassSepPhyloNormal {7, 8, 9, 10} ∧
        fig2SepNormalExample ∉ ClassSepPhyloSFLevelOne {7, 8, 9, 10} ∧
        fig2SepNormalExample ∉ ClassBinaryNormal {7, 8, 9, 10}) ∧
      (fig2StrongNormalExample ∈ ClassStrongNormal {7, 8, 9, 10} ∧
        ¬ fig2StrongNormalExample.HasTwoLCAProperty) ∧
      (fig6N ∈ ClassBinaryNormal {7, 8, 9, 10} ∧ ¬ fig6N.HasTwoLCAProperty) ∧
      (fig6N' ∈ ClassStrongNormal {7, 8, 9, 10} ∧ ¬ fig6N'.HasTwoLCAProperty) := by
  obtain ⟨h1L, _, _, _, h1Tree, h1Phylo, _⟩ := fig1_noEncode
  obtain ⟨h4NL, h4N'L, _, h4Reg, h4L1, _, _, _, _,
    h4'Net, h4'Bin, h4'L1, _, _, h4'Norm, _, _, _⟩ := fig4_normal_not_encoded
  obtain ⟨_, h6'L, _, _, _, _, _, _, h6Not2, _, _, h6'Net, h6'SP, h6'Norm, _, h6'Not2, _⟩ :=
    fig6_binNormal_not_twoLCAProperty
  obtain ⟨_, _, _, ⟨hRBIn, hRBNotWH⟩, ⟨hStNIn, _⟩, ⟨hSNIn, hSNNotSepL1, hSNNotBinN⟩,
    ⟨hWHIn, hWHNotL1⟩, _, ⟨h6In, _⟩, _, _, _, _⟩ := fig2_examples_and_strict_inclusions
  obtain ⟨h2_1, h3_2, h3_6, _, _, h6_5, h8_7, _, h10_9, h10_8, _⟩ :=
    thm_classes_subclass_inclusions ({4, 5, 6} : Finset ℕ)
  have h4Indeg : fig4N.indeg 5 = 2 := (mkListDAG_indeg_eq _ _ _ _ 5).trans (by decide)
  have h4NotTree : ¬ fig4N.IsTree := fun hT ↦ hT.2 5 (by decide) ⟨by decide, by omega⟩
  have h4'Indeg : fig4N'.indeg 3 = 2 := (mkListDAG_indeg_eq _ _ _ _ 3).trans (by decide)
  have h4'NotTree : ¬ fig4N'.IsTree := fun hT ↦ hT.2 3 (by decide) ⟨by decide, by omega⟩
  have hc3 : fig4N ∈ ClassRegularLevelOne {4, 5, 6} := ⟨h4NL, h4Reg, h4L1⟩
  have hc2 : fig4N ∈ ClassStrongNormal2LCA {4, 5, 6} := h3_2 hc3
  have hc6 : fig4N ∈ ClassRegularClosedWH {4, 5, 6} := h3_6 hc3
  have hc10 : fig4N' ∈ ClassSFBinaryLevelOne {4, 5, 6} := ⟨h4N'L, h4'Net, h4'Norm.2, h4'Bin, h4'L1⟩
  have hc8 : fig4N' ∈ ClassBinaryNormal2LCA {4, 5, 6} := h10_8 hc10
  have hStNNot2 : ¬ fig2StrongNormalExample.HasTwoLCAProperty := by
    have hL : fig2StrongNormalExample.leaves = [7, 8, 9, 10].toFinset := by
      rw [fig2StrongNormalExample, mkListDAG_leaves_eq]; decide
    rw [fig2StrongNormalExample, mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hL]; decide
  exact ⟨⟨h1L, h1Tree, h1Phylo⟩,
    ⟨h4NotTree, hc3, hc2, h2_1 hc2, hc6, h6_5 hc6⟩,
    ⟨h4'NotTree, hc10, h10_9 hc10, hc8, h8_7 hc8⟩,
    ⟨hWHIn, hWHNotL1⟩,
    ⟨hRBIn, hRBNotWH⟩,
    ⟨hSNIn, hSNNotSepL1, hSNNotBinN⟩,
    ⟨hStNIn, hStNNot2⟩,
    ⟨h6In, h6Not2⟩,
    ⟨⟨h6'L, h6'Net, h6'SP, h6'Norm⟩, h6'Not2⟩⟩

end FigureTwoExamples

end Papers.arxiv_2606_16963
