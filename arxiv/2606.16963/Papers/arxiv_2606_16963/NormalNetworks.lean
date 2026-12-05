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

public import Papers.arxiv_2606_16963.EncodingPrinciple

/-!
# Encoding Normal and Level-1 Phylogenetic Networks by Pairwise LCA Relations

This module formalizes Section 6 of Marc Hellmuth, Anna Lindeberg, and
Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor Constraints*
(`arXiv:2606.16963v1`):

1. **Tree-child and normal network foundations**:
   tree-path ancestor comparability (`DAG.anc_of_reflTransGen_treeEdge`,
   `DAG.anc_or_treePath_of_reflTransGen_treeEdge`, `DAG.anc_comparable_of_reflTransGen_treeEdge`),
   existence of tree-leaf descendants in tree-child DAGs
   (`DAG.IsTreeChild.exists_tree_leaf_descendant`), and characterization of 2-lca-relevant and
   non-2-lca-relevant vertices in normal DAGs by out-degree
   (`DAG.IsNormal.mem_lca2Verts_iff_outdeg_ne_one`,
   `DAG.IsNormal.mem_notLca2Verts_iff_outdeg_eq_one`).
2. **Strong-phylogenetic normal networks**:
   2-lca-relevance and 2-regularization invariance $\mathrm{Reg}_2(N) = N$
   (`DAG.IsNormal.isTwoLCARelevant_of_isStrongPhylogenetic`,
   `DAG.IsNormal.reg₂_eq_self_of_isStrongPhylogenetic`), encoding of strong-phylogenetic normal
   networks by $\trianglelefteq$ (`isEncodedByRel_strongPhylogenetic_normal`), and canonical DAG
   reconstruction (`str_normal_iso_to_canonical`, `str_normal_leafMapIso_sumCanonicalDAG`).
3. **2-Regularization of normal networks**:
   characterizations of $\overline{\mathfrak{lca}}_2(N)$, preservation of normality and
   strong-phylogeneticity under $N \ominus \overline{\mathfrak{lca}}_2(N)$, identity
   $\mathrm{Reg}_2(N) = N \ominus \overline{\mathfrak{lca}}_2(N)$, and combined characterization
   `DAG.ominus_outdeg1_normal`.
4. **Separated phylogenetic normal networks**:
   bijective correspondence between $\overline{\mathfrak{lca}}_2(N)$ and hybrid vertices of
   $\mathrm{Reg}_2(N)$, canonical hybrid reinsertion `DAG.reinsertSeparatedHybrids`, polynomial
   reconstruction from $\mathrm{Reg}_2(N)$
   (`DAG.IsNormal.leafMapIso_reinsertSeparatedHybrids_sumCanonicalDAG`), and
   encoding by $\trianglelefteq$ (`isEncodedByRel_separated_phylogenetic_normal`).
5. **Level-1 and binary network encodings**:
   encoding by $\trianglelefteq$ of binary normal networks (`isEncodedByRel_binary_normal`),
   separated phylogenetic shortcut-free level-1 networks
   (`isEncodedByRel_separated_phylogenetic_shortcutFree_levelOne`), and shortcut-free binary
   level-1 networks (`isEncodedByRel_shortcutFree_binary_levelOne`, `cor_normal_rel`).

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{sec:normal}`,
  `\label{cor:normal-rel}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

variable {V : Type*}

namespace DAG

noncomputable instance instDecidableIsHybrid [DecidableEq V] (G : DAG V) (v : V) :
    Decidable (G.IsHybrid v) :=
  inferInstanceAs (Decidable (v ∈ G.V ∧ 2 ≤ G.indeg v))

/-! ### 1. Tree-Child and Normal Network Foundations -/

/-- Any tree-path in $G$ is a directed path in $G$. -/
theorem anc_of_reflTransGen_treeEdge {G : DAG V} {u v : V} (hu : u ∈ G.V)
    (h : ReflTransGen G.TreeEdge u v) : G.Anc v u := by
  induction h with
  | refl => exact G.anc_refl hu
  | tail _ hbc ih => exact G.anc_trans (G.anc_of_mem_E hbc.1) ih

/-- Dichotomy for ancestors of the endpoint of a tree-path: if there is a tree-path from $u$ to $x$
and $x \preceq_G w$, then either $u \preceq_G w$ or $w$ lies on the tree-path from $u$ to $x$. -/
theorem anc_or_treePath_of_reflTransGen_treeEdge {G : DAG V} {u x w : V}
    (hux : ReflTransGen G.TreeEdge u x) (hxw : G.Anc x w) :
    G.Anc u w ∨ (ReflTransGen G.TreeEdge u w ∧ ReflTransGen G.TreeEdge w x) := by
  induction hux with
  | refl => exact Or.inl hxw
  | tail hua hab ih =>
    rcases hxw with ⟨_, hwV, hwb⟩
    rcases ReflTransGen.cases_tail hwb with rfl | ⟨p, hwp, hpb⟩
    · exact Or.inr ⟨hua.tail hab, ReflTransGen.refl⟩
    · have hpa := hab.parent_eq hpb; subst hpa
      rcases ih ⟨G.fst_mem_V hab.1, hwV, hwp⟩ with huw | ⟨huw, hwa⟩
      · exact Or.inl huw
      · exact Or.inr ⟨huw, hwa.tail hab⟩

/-- If there is a tree-path from $u$ to $x$ in $G$, then every ancestor $w$ of $x$ is comparable
with $u$ under $\preceq_G$. -/
theorem anc_comparable_of_reflTransGen_treeEdge {G : DAG V} {u x w : V} (hu : u ∈ G.V)
    (hux : ReflTransGen G.TreeEdge u x) (hxw : G.Anc x w) :
    G.Anc u w ∨ G.Anc w u := by
  rcases anc_or_treePath_of_reflTransGen_treeEdge hux hxw with huw | ⟨huw, _⟩
  · exact Or.inl huw
  · exact Or.inr (anc_of_reflTransGen_treeEdge hu huw)

/-- If $(u, v_1)$ is a tree-edge and there is a tree-path from $v_1$ to $x$, then every ancestor
$w$ of $x$ satisfies $u \preceq_G w$ or $w \preceq_G v_1$. -/
theorem anc_or_anc_child_of_treeEdge_of_reflTransGen_treeEdge {G : DAG V} {u v₁ x w : V}
    (huv₁ : G.TreeEdge u v₁) (hv₁x : ReflTransGen G.TreeEdge v₁ x) (hxw : G.Anc x w) :
    G.Anc u w ∨ G.Anc w v₁ := by
  have hv₁V : v₁ ∈ G.V := G.snd_mem_V huv₁.1
  rcases anc_or_treePath_of_reflTransGen_treeEdge hv₁x hxw with hv₁w | ⟨hv₁w, _⟩
  · rcases hv₁w with ⟨_, hwV, hwv₁⟩
    rcases ReflTransGen.cases_tail hwv₁ with rfl | ⟨p, hwp, hpv₁⟩
    · exact Or.inr (G.anc_refl hv₁V)
    · have hpu : p = u := huv₁.parent_eq hpv₁; subst hpu
      exact Or.inl ⟨G.fst_mem_V huv₁.1, hwV, hwp⟩
  · exact Or.inr (anc_of_reflTransGen_treeEdge hv₁V hv₁w)

/-- In a tree-child DAG $G$, every vertex $u \in V(G)$ has a tree-path to some leaf
$x \in \mathrm{leaves}(G)$, and every ancestor $w$ of $x$ is comparable with $u$ under
$\preceq_G$. -/
theorem IsTreeChild.exists_tree_leaf_descendant {G : DAG V} (hTC : G.IsTreeChild)
    {u : V} (hu : u ∈ G.V) :
    ∃ x ∈ G.leaves, ReflTransGen G.TreeEdge u x ∧ G.Anc x u ∧
      ∀ w, G.Anc x w → G.Anc u w ∨ G.Anc w u := by
  classical
  let S := G.V.filter (fun z ↦ ReflTransGen G.TreeEdge u z)
  obtain ⟨x, hxS, hmin⟩ :=
    S.exists_minimalFor (fun z ↦ (G.V.filter (fun w ↦ G.Anc w z)).card)
      ⟨u, mem_filter.mpr ⟨hu, ReflTransGen.refl⟩⟩
  rcases mem_filter.mp hxS with ⟨hxV, hux⟩
  have hxL : x ∈ G.leaves := by
    by_contra hxNL
    obtain ⟨c, hxc, hcind⟩ := hTC x hxV hxNL
    have hcS : c ∈ S := mem_filter.mpr ⟨G.snd_mem_V hxc, hux.tail ⟨hxc, hcind⟩⟩
    have hssub : G.V.filter (fun w ↦ G.Anc w c) ⊂ G.V.filter (fun w ↦ G.Anc w x) := by
      rw [ssubset_iff_subset_ne]
      refine ⟨fun w hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1,
        G.anc_trans (mem_filter.mp hw).2 (G.anc_of_mem_E hxc)⟩, fun heq ↦ ?_⟩
      have hx_in : x ∈ G.V.filter (fun w ↦ G.Anc w c) :=
        heq ▸ mem_filter.mpr ⟨hxV, G.anc_refl hxV⟩
      exact (G.strictAnc_of_mem_E hxc).2
        (G.anc_antisymm (G.anc_of_mem_E hxc) (mem_filter.mp hx_in).2)
    exact Nat.not_lt.mpr (hmin hcS (card_lt_card hssub).le) (card_lt_card hssub)
  exact ⟨x, hxL, hux, anc_of_reflTransGen_treeEdge hu hux,
    fun w hxw ↦ anc_comparable_of_reflTransGen_treeEdge hu hux hxw⟩

/-- In a shortcut-free DAG, two distinct children of the same vertex are incomparable under
$\preceq_G$. -/
theorem IsShortcutFree.not_anc_of_mem_E_of_ne {G : DAG V} (hSF : G.IsShortcutFree)
    {u v₁ v₂ : V} (hv₁ : (u, v₁) ∈ G.E) (hv₂ : (u, v₂) ∈ G.E) (hne : v₁ ≠ v₂) :
    ¬ G.Anc v₁ v₂ :=
  fun hanc ↦ hSF u v₁ ⟨hv₁, v₂, G.snd_mem_V hv₂, ⟨hanc, hne⟩, G.strictAnc_of_mem_E hv₂⟩

/-- In any DAG $G$, a vertex $u \in V(G)$ of out-degree $1$ cannot be the least common ancestor of
any pair of leaves, and therefore belongs to $\overline{\mathfrak{lca}}_2(G)$. -/
theorem notMem_lca2Verts_of_outdeg_eq_one {G : DAG V} {u : V}
    (hout : G.outdeg u = 1) : u ∉ G.lca2Verts := by
  intro huL
  rcases mem_lca2Verts.mp huL with ⟨x, hxL, y, hyL, hxy⟩
  rcases card_eq_one.mp hout with ⟨c, hc⟩
  have huc : (u, c) ∈ G.E := mem_outNeighbors.mp (hc ▸ mem_singleton_self c)
  have hchild : ∀ z ∈ G.leaves, G.Anc z u → G.Anc z c := fun z hzL hzu ↦ by
    have hne : z ≠ u := fun h ↦ by have := (mem_leaves.mp (h ▸ hzL)).2; omega
    rcases strictAnc_iff_transGen.mp ⟨hzu, hne⟩ with ⟨hzV, _, htr⟩
    rcases TransGen.head'_iff.mp htr with ⟨w, huw, hwz⟩
    have hwc : w = c := mem_singleton.mp (hc ▸ mem_outNeighbors.mpr huw); subst hwc
    exact ⟨hzV, G.snd_mem_V huc, hwz⟩
  exact (G.strictAnc_of_mem_E huc).2
    (hxy.1.2 c ⟨hchild x hxL hxy.1.1.1, hchild y hyL hxy.1.1.2⟩ (G.anc_of_mem_E huc))

/-- In a normal DAG $N$, every vertex $u \in V(N)$ with $\mathrm{outdeg}_N(u) \ge 2$ is the unique
least common ancestor of two leaves. -/
theorem IsNormal.mem_lca2Verts_of_two_le_outdeg {N : DAG V} (hN : N.IsNormal)
    {u : V} (hu : u ∈ N.V) (hout : 2 ≤ N.outdeg u) : u ∈ N.lca2Verts := by
  classical
  have huNL : u ∉ N.leaves := fun huL ↦ by have := (mem_leaves.mp huL).2; omega
  obtain ⟨v₁, huv₁, hinv₁⟩ := hN.1 u hu huNL
  have hpos : 0 < ((N.outNeighbors u).erase v₁).card := by
    rw [card_erase_of_mem (mem_outNeighbors.mpr huv₁)]; change 0 < N.outdeg u - 1; omega
  obtain ⟨v₂, hv₂_er⟩ := card_pos.mp hpos
  rcases mem_erase.mp hv₂_er with ⟨hv₂_ne, hv₂_mem⟩
  have huv₂ : (u, v₂) ∈ N.E := mem_outNeighbors.mp hv₂_mem
  have hv₁V : v₁ ∈ N.V := N.snd_mem_V huv₁
  obtain ⟨x, hxL, hv₁x, hxv₁, _⟩ := hN.1.exists_tree_leaf_descendant hv₁V
  obtain ⟨y, hyL, _, hyv₂, hcomp_y⟩ := hN.1.exists_tree_leaf_descendant (N.snd_mem_V huv₂)
  refine mem_lca2Verts.mpr ⟨x, hxL, y, hyL, isUniqueLCA_iff_least.mpr
    ⟨⟨N.anc_trans hxv₁ (N.anc_of_mem_E huv₁), N.anc_trans hyv₂ (N.anc_of_mem_E huv₂)⟩,
    fun w ⟨hxw, hyw⟩ ↦ ?_⟩⟩
  rcases anc_or_anc_child_of_treeEdge_of_reflTransGen_treeEdge ⟨huv₁, hinv₁⟩ hv₁x hxw with
    huw | hwv₁
  · exact huw
  · rcases hcomp_y w hyw with hv₂w | hwv₂
    · exact (hN.2.not_anc_of_mem_E_of_ne huv₂ huv₁ hv₂_ne (N.anc_trans hv₂w hwv₁)).elim
    · rcases anc_or_treePath_of_reflTransGen_treeEdge hv₁x hxw with hv₁w | ⟨hv₁w, _⟩
      · exact (hN.2.not_anc_of_mem_E_of_ne huv₁ huv₂ (Ne.symm hv₂_ne)
          (N.anc_trans hv₁w hwv₂)).elim
      · rcases anc_comparable_of_reflTransGen_treeEdge hv₁V hv₁w hwv₂ with hv₁v₂ | hv₂v₁
        · exact (hN.2.not_anc_of_mem_E_of_ne huv₁ huv₂ (Ne.symm hv₂_ne) hv₁v₂).elim
        · exact (hN.2.not_anc_of_mem_E_of_ne huv₂ huv₁ hv₂_ne hv₂v₁).elim

/-- In a normal DAG $N$, a vertex $u \in V(N)$ belongs to $\mathfrak{lca}_2(N)$ if and only if
$\mathrm{outdeg}_N(u) \neq 1$. -/
theorem IsNormal.mem_lca2Verts_iff_outdeg_ne_one {N : DAG V} (hN : N.IsNormal) {u : V} :
    u ∈ N.lca2Verts ↔ u ∈ N.V ∧ N.outdeg u ≠ 1 := by
  refine ⟨fun huL ↦ ⟨N.lca2Verts_subset_V huL, fun h1 ↦ N.notMem_lca2Verts_of_outdeg_eq_one h1 huL⟩,
    ?_⟩
  rintro ⟨huV, hne1⟩
  by_cases h0 : N.outdeg u = 0
  · exact N.leaves_subset_lca2Verts (mem_leaves.mpr ⟨huV, h0⟩)
  · exact hN.mem_lca2Verts_of_two_le_outdeg huV (by omega)

/-- In a normal DAG $N$, a vertex $u \in V(N)$ belongs to $\overline{\mathfrak{lca}}_2(N)$ if and
only if $\mathrm{outdeg}_N(u) = 1$. -/
theorem IsNormal.mem_notLca2Verts_iff_outdeg_eq_one {N : DAG V} (hN : N.IsNormal) {u : V} :
    u ∈ N.notLca2Verts ↔ u ∈ N.V ∧ N.outdeg u = 1 := by
  rw [mem_notLca2Verts, hN.mem_lca2Verts_iff_outdeg_ne_one]; tauto

/-! ### 2. Strong-Phylogenetic Normal Networks -/

/-- Every strong-phylogenetic normal DAG is 2-lca-relevant. -/
theorem IsNormal.isTwoLCARelevant_of_isStrongPhylogenetic {N : DAG V}
    (hN : N.IsNormal) (hSP : N.IsStrongPhylogenetic) : N.IsTwoLCARelevant :=
  fun v hv ↦ mem_lca2Verts.mp (hN.mem_lca2Verts_iff_outdeg_ne_one.mpr ⟨hv, hSP v hv⟩)

/-- For every strong-phylogenetic normal DAG $N$, $\mathrm{Reg}_2(N) = N$. -/
theorem IsNormal.reg₂_eq_self_of_isStrongPhylogenetic {N : DAG V}
    (hN : N.IsNormal) (hSP : N.IsStrongPhylogenetic) : N.reg₂ = N :=
  ((N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
    ⟨hN.isTwoLCARelevant_of_isStrongPhylogenetic hSP, hN.2⟩).symm

end DAG

/-- The class of strong-phylogenetic normal networks is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_strongPhylogenetic_normal :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsStrongPhylogenetic ∧ N.IsNormal} :=
  isEncodedByRel_of_reg₂_iso_self fun N ⟨_, hSP, hN⟩ ↦ by
    rw [hN.reg₂_eq_self_of_isStrongPhylogenetic hSP]
    exact DAG.Iso.refl N

/-- The class $\mathcal{C}$ of strong-phylogenetic normal networks is encoded by $\trianglelefteq$,
every $N \in \mathcal{C}$ is 2-lca-relevant with $\mathrm{Reg}_2(N) = N$, and every
$N \in \mathcal{C}$ is isomorphic to the canonical DAG $\mathscr{G}_{\trianglelefteq_N}$. -/
theorem str_normal_iso_to_canonical [Infinite V] :
    let C := {N : DAG V | N.IsNetwork ∧ N.IsStrongPhylogenetic ∧ N.IsNormal}
    IsEncodedByRel C ∧
      (∀ N ∈ C, N.IsTwoLCARelevant ∧ N.reg₂ = N ∧ N.Iso (canonicalDAG N.lcaRel)) := by
  refine ⟨isEncodedByRel_strongPhylogenetic_normal, fun N ⟨_, hSP, hN⟩ ↦ ?_⟩
  have hrel := hN.isTwoLCARelevant_of_isStrongPhylogenetic hSP
  have hreg := hN.reg₂_eq_self_of_isStrongPhylogenetic hSP
  have hIso := N.reg₂_iso_canonicalDAG_lcaRel
  rw [hreg] at hIso
  exact ⟨hrel, hreg, hIso⟩

/-- Polynomial-size canonical reconstruction from $\trianglelefteq_N$ for strong-phylogenetic
normal networks without `[Infinite V]`. -/
theorem str_normal_leafMapIso_sumCanonicalDAG {N : DAG V}
    (hSP : N.IsStrongPhylogenetic) (hN : N.IsNormal) :
    N.LeafMapIso (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty) Sum.inl ∧
      (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty).V.card ≤
        (pairs2 N.leaves).card ∧
      (pairs2 N.leaves).card ≤ N.leaves.card ^ 2 ∧
      (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty).E.card ≤ N.leaves.card ^ 4 := by
  classical
  exact poly_reconstruct_from_lcaRel
    (Or.inl ⟨hN.2, hN.isTwoLCARelevant_of_isStrongPhylogenetic hSP⟩)

/-! ### 3. 2-Regularization of Normal Networks -/

namespace DAG

private lemma notMem_notLca2Verts_of_mem_leaves (G : DAG V) :
    ∀ x ∈ G.leaves, x ∉ G.notLca2Verts :=
  fun _ hx hxN ↦ (mem_notLca2Verts.mp hxN).2 (G.leaves_subset_lca2Verts hx)

private lemma exists_mem_V_notMem_notLca2Verts (G : DAG V) :
    ∃ x ∈ G.V, x ∉ G.notLca2Verts :=
  G.exists_mem_V_notMem_of_disjoint_leaves G.notMem_notLca2Verts_of_mem_leaves

private lemma mem_reg₂_V_iff (G : DAG V) {u : V} :
    u ∈ G.reg₂.V ↔ u ∈ G.lca2Verts := by
  change u ∈ (G.ominus G.notLca2Verts).V ↔ u ∈ G.lca2Verts
  rw [mem_ominus_V_of_nonempty G.exists_mem_V_notMem_notLca2Verts, mem_notLca2Verts]
  exact ⟨fun ⟨_, hnot⟩ ↦ by_contra fun huL ↦ hnot ⟨by assumption, huL⟩,
    fun huL ↦ ⟨G.lca2Verts_subset_V huL, fun ⟨_, hnot⟩ ↦ hnot huL⟩⟩

/-- For a normal DAG $N$, $\overline{\mathfrak{lca}}_2(N) =
\{v \in V(N) \mid \mathrm{outdeg}_N(v) = 1\}$. -/
theorem IsNormal.notLca2Verts_eq_filter_outdeg_one {N : DAG V} (hN : N.IsNormal) :
    N.notLca2Verts = N.V.filter (fun v ↦ N.outdeg v = 1) := by
  ext v; rw [hN.mem_notLca2Verts_iff_outdeg_eq_one, mem_filter]

/-- For a phylogenetic normal DAG $N$, $\overline{\mathfrak{lca}}_2(N)$ is the set of hybrid
vertices of $N$ that have a unique child. -/
theorem IsNormal.notLca2Verts_eq_hybrids_outdeg_one_of_isPhylogenetic [DecidableEq V] {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) :
    N.notLca2Verts = N.V.filter (fun v ↦ N.IsHybrid v ∧ N.outdeg v = 1) := by
  ext v; rw [hN.mem_notLca2Verts_iff_outdeg_eq_one, mem_filter, isHybrid_iff]
  refine ⟨fun ⟨hvV, hout⟩ ↦ ⟨hvV, ⟨hvV, ?_⟩, hout⟩, fun ⟨hvV, _, hout⟩ ↦ ⟨hvV, hout⟩⟩
  have hin : ¬ N.indeg v ≤ 1 := fun hle ↦ hP v hvV ⟨hout, hle⟩; omega

/-- Every vertex $u \in \overline{\mathfrak{lca}}_2(N)$ in a normal DAG $N$ has a unique child $c$,
and $(u, c)$ is a tree-edge of $N$. -/
theorem IsNormal.exists_unique_treeChild_of_mem_notLca2Verts {N : DAG V} (hN : N.IsNormal)
    {u : V} (hu : u ∈ N.notLca2Verts) :
    ∃ c, N.TreeEdge u c ∧ ∀ w, (u, w) ∈ N.E ↔ w = c := by
  rcases hN.mem_notLca2Verts_iff_outdeg_eq_one.mp hu with ⟨huV, hout⟩
  have huNL : u ∉ N.leaves := fun huL ↦ by have := (mem_leaves.mp huL).2; omega
  obtain ⟨c, huc, hinc⟩ := hN.1 u huV huNL
  rcases card_eq_one.mp hout with ⟨c', hc'⟩
  have hcc' : c = c' := mem_singleton.mp (hc' ▸ mem_outNeighbors.mpr huc); subst hcc'
  refine ⟨c, ⟨huc, hinc⟩, fun w ↦ ?_⟩; rw [← mem_outNeighbors, hc', mem_singleton]

private lemma IsNormal.internalWalkIn_notLca2Verts_decomp {N : DAG V} (hN : N.IsNormal)
    {p q : V} (hw : N.InternalWalkIn N.notLca2Verts p q) :
    ∃ w, (p, w) ∈ N.E ∧ ReflTransGen N.TreeEdge w q ∧
      ∀ z, ReflTransGen N.TreeEdge w z → ReflTransGen N.TreeEdge z q → z ≠ q →
        z ∈ N.notLca2Verts := by
  induction hw with
  | edge hab =>
    refine ⟨_, hab, ReflTransGen.refl, fun z hbz hzb hne ↦ ?_⟩
    have hbV := N.snd_mem_V hab
    exact (hne (N.anc_antisymm (anc_of_reflTransGen_treeEdge hbV hbz)
      (anc_of_reflTransGen_treeEdge (anc_of_reflTransGen_treeEdge hbV hbz).1 hzb))).elim
  | cons haw hwN _ ih =>
    rcases ih with ⟨w', hww', hw'c, hinter⟩
    obtain ⟨c₀, hwc₀, huniq⟩ := hN.exists_unique_treeChild_of_mem_notLca2Verts hwN
    have hw'_eq : w' = c₀ := (huniq w').mp hww'; subst hw'_eq
    refine ⟨_, haw, ReflTransGen.head hwc₀ hw'c, fun z hwz hzc hne ↦ ?_⟩
    have hwV := N.snd_mem_V haw
    have hzw := anc_of_reflTransGen_treeEdge hwV hwz
    have hcz := anc_of_reflTransGen_treeEdge hzw.1 hzc
    rcases anc_or_treePath_of_reflTransGen_treeEdge hw'c hcz with hc₀z | ⟨hc₀z, hzc'⟩
    · rcases hc₀z with ⟨_, hzV, hzc₀_path⟩
      rcases ReflTransGen.cases_tail hzc₀_path with rfl | ⟨u, hzu, huc₀⟩
      · exact hinter w' ReflTransGen.refl hw'c hne
      · have huw := hwc₀.parent_eq huc₀; subst huw
        exact (N.anc_antisymm hzw ⟨hwV, hzV, hzu⟩) ▸ hwN
    · exact hinter z hc₀z hzc' hne

private lemma InternalWalkIn.cases_tail {G : DAG V} {W : Finset V} {p q : V}
    (h : G.InternalWalkIn W p q) :
    (p, q) ∈ G.E ∨ ∃ z ∈ W, G.InternalWalkIn W p z ∧ (z, q) ∈ G.E := by
  induction h with
  | edge hpq => exact Or.inl hpq
  | cons haw hwW _ ih =>
    rcases ih with hwb | ⟨z, hzW, hwz, hzb⟩
    · exact Or.inr ⟨_, hwW, InternalWalkIn.edge haw, hwb⟩
    · exact Or.inr ⟨z, hzW, InternalWalkIn.cons haw hwW hwz, hzb⟩

private lemma TreeEdge.internalWalkIn_iff_of_notMem {G : DAG V} {W : Finset V} {u q p : V}
    (huq : G.TreeEdge u q) (hpW : p ∉ W) :
    G.InternalWalkIn W p q ↔ (u ∉ W ∧ p = u) ∨ (u ∈ W ∧ G.InternalWalkIn W p u) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases h.cases_tail with hpq | ⟨z, hzW, hpz, hzq⟩
    · exact Or.inl ⟨huq.parent_eq hpq ▸ hpW, huq.parent_eq hpq⟩
    · exact Or.inr ⟨huq.parent_eq hzq ▸ hzW, huq.parent_eq hzq ▸ hpz⟩
  · rintro (⟨_, rfl⟩ | ⟨huW, hpu⟩)
    · exact InternalWalkIn.edge huq.1
    · exact hpu.trans huW (InternalWalkIn.edge huq.1)

private lemma IsNormal.exists_exit_of_treeEdge {N : DAG V} (hN : N.IsNormal) :
    ∀ n : ℕ, ∀ {w : V}, w ∈ N.V →
      (by classical exact (N.V.filter (fun z ↦ N.Anc z w)).card) ≤ n →
      ∃ c ∈ N.V, c ∉ N.notLca2Verts ∧
        ∀ p, p ∉ N.notLca2Verts →
          (N.InternalWalkIn N.notLca2Verts p c ↔ N.InternalWalkIn N.notLca2Verts p w)
  | 0, w, hwV, hcard => by
    classical
    have hpos : 0 < (N.V.filter (fun z ↦ N.Anc z w)).card :=
      card_pos.mpr ⟨w, mem_filter.mpr ⟨hwV, N.anc_refl hwV⟩⟩
    omega
  | n + 1, w, hwV, hcard => by
    classical
    by_cases hwN : w ∈ N.notLca2Verts
    · obtain ⟨w', hww', _⟩ := hN.exists_unique_treeChild_of_mem_notLca2Verts hwN
      have hw'V : w' ∈ N.V := N.snd_mem_V hww'.1
      have hssub : N.V.filter (fun z ↦ N.Anc z w') ⊂ N.V.filter (fun z ↦ N.Anc z w) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1,
          N.anc_trans (mem_filter.mp hz).2 (N.anc_of_mem_E hww'.1)⟩, fun heq ↦ ?_⟩
        have hw_in : w ∈ N.V.filter (fun z ↦ N.Anc z w') :=
          heq ▸ mem_filter.mpr ⟨hwV, N.anc_refl hwV⟩
        exact (N.strictAnc_of_mem_E hww'.1).2
          (N.anc_antisymm (N.anc_of_mem_E hww'.1) (mem_filter.mp hw_in).2)
      obtain ⟨c, hcV, hcN, hiff⟩ := hN.exists_exit_of_treeEdge n hw'V
        (Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hssub) hcard))
      refine ⟨c, hcV, hcN, fun p hpW ↦ ?_⟩
      rw [hiff p hpW, hww'.internalWalkIn_iff_of_notMem hpW]
      simp [hwN]
    · exact ⟨w, hwV, hwN, fun _ _ ↦ Iff.rfl⟩

/-- For a normal DAG $N$, $N \ominus \overline{\mathfrak{lca}}_2(N)$ is strong-phylogenetic and
normal. -/
theorem IsNormal.ominus_notLca2Verts_isStrongPhylogenetic_and_isNormal {N : DAG V}
    (hN : N.IsNormal) :
    (N.ominus N.notLca2Verts).IsStrongPhylogenetic ∧ (N.ominus N.notLca2Verts).IsNormal := by
  have hne := N.exists_mem_V_notMem_notLca2Verts
  generalize hM_eq : N.ominus N.notLca2Verts = M
  have hMV : ∀ {u : V}, u ∈ M.V ↔ u ∈ N.V ∧ u ∉ N.notLca2Verts := fun {_} ↦ by
    rw [← hM_eq, mem_ominus_V_of_nonempty hne]
  have hME : M.E = N.ominusArcs N.notLca2Verts := by
    rw [← hM_eq, ominus_E_of_nonempty hne]
  have hMleaves : M.leaves = N.leaves := by
    rw [← hM_eq, N.ominus_leaves N.notMem_notLca2Verts_of_mem_leaves]
  have hManc : ∀ {u v : V}, u ∈ N.V → u ∉ N.notLca2Verts → v ∈ N.V → v ∉ N.notLca2Verts →
      (N.Anc u v ↔ M.Anc u v) := fun huV huW hvV hvW ↦ by
    rw [← hM_eq]
    exact N.ominus_anc_iff hne huV huW hvV hvW
  clear hM_eq
  have hSF : M.IsShortcutFree := by
    intro u c ⟨huc, z, hzMV, hcz, hzu⟩
    rw [hME, mem_ominusArcs] at huc
    rcases huc with ⟨⟨huV, huW⟩, ⟨hcV, hcW⟩, hwalk⟩
    rcases hMV.mp hzMV with ⟨hzV, hzW⟩
    have hczN : N.StrictAnc c z := ⟨(hManc hcV hcW hzV hzW).mpr hcz.1, hcz.2⟩
    have hzuN : N.StrictAnc z u := ⟨(hManc hzV hzW huV huW).mpr hzu.1, hzu.2⟩
    rcases hN.internalWalkIn_notLca2Verts_decomp hwalk with ⟨w, huw, hwc, hinter⟩
    rcases anc_or_treePath_of_reflTransGen_treeEdge hwc hczN.1 with hwz | ⟨hwz, hzc⟩
    · have hwz_ne : w ≠ z := by
        rintro rfl
        exact hczN.2 (by_contra fun hne' ↦ hzW (hinter w ReflTransGen.refl hwc (Ne.symm hne')))
      exact hN.2 u w ⟨huw, z, hzV, ⟨hwz, hwz_ne⟩, hzuN⟩
    · exact hzW (hinter z hwz hzc hczN.2.symm)
  have hTC : M.IsTreeChild := by
    intro v hvMV hvML
    rcases hMV.mp hvMV with ⟨hvV, hvW⟩
    obtain ⟨w, hvw, hinw⟩ := hN.1 v hvV (hMleaves ▸ hvML)
    have hvw_tree : N.TreeEdge v w := ⟨hvw, hinw⟩
    obtain ⟨c, hcV, hcW, hiff⟩ := hN.exists_exit_of_treeEdge _ (N.snd_mem_V hvw) le_rfl
    have hpar_iff : ∀ p, (p, c) ∈ M.E ↔ p = v := fun p ↦ by
      rw [hME, mem_ominusArcs]
      refine ⟨fun ⟨⟨_, hpW⟩, _, hpc⟩ ↦ ?_, fun hpv ↦ ?_⟩
      · rcases (hvw_tree.internalWalkIn_iff_of_notMem hpW).mp ((hiff p hpW).mp hpc) with
          ⟨_, hEq⟩ | ⟨hvw_in, _⟩
        · exact hEq
        · exact (hvW hvw_in).elim
      · subst hpv
        exact ⟨⟨hvV, hvW⟩, ⟨hcV, hcW⟩, (hiff p hvW).mpr (InternalWalkIn.edge hvw)⟩
    refine ⟨c, (hpar_iff v).mpr rfl, ?_⟩
    have hEq : M.inNeighbors c = {v} := by
      ext p
      rw [mem_inNeighbors, mem_singleton, hpar_iff]
    rw [indeg_def, hEq, card_singleton]
  have hSP : M.IsStrongPhylogenetic := by
    intro v hvMV hout1
    rcases hMV.mp hvMV with ⟨hvV, hvW⟩
    have hnotL : v ∉ M.lca2Verts := M.notMem_lca2Verts_of_outdeg_eq_one hout1
    have hvL_N : v ∈ N.lca2Verts := by_contra fun h ↦ hvW (mem_notLca2Verts.mpr ⟨hvV, h⟩)
    rcases mem_lca2Verts.mp hvL_N with ⟨x, hxL, y, hyL, hxy⟩
    have hxV := N.leaves_subset_V hxL
    have hyV := N.leaves_subset_V hyL
    have hxW := N.notMem_notLca2Verts_of_mem_leaves x hxL
    have hyW := N.notMem_notLca2Verts_of_mem_leaves y hyL
    have hxyM : M.IsUniqueLCA x y v := by
      rw [isUniqueLCA_iff_least] at hxy ⊢
      refine ⟨⟨(hManc hxV hxW hvV hvW).mp hxy.1.1,
        (hManc hyV hyW hvV hvW).mp hxy.1.2⟩, fun w ⟨hxw, hyw⟩ ↦ ?_⟩
      rcases hMV.mp hxw.2.1 with ⟨hwV, hwW⟩
      exact (hManc hvV hvW hwV hwW).mp (hxy.2 w
        ⟨(hManc hxV hxW hwV hwW).mpr hxw, (hManc hyV hyW hwV hwW).mpr hyw⟩)
    exact hnotL (mem_lca2Verts.mpr ⟨x, hMleaves.symm ▸ hxL, y, hMleaves.symm ▸ hyL, hxyM⟩)
  exact ⟨hSP, hTC, hSF⟩

/-- For a normal DAG $N$, $\mathrm{Reg}_2(N) = N \ominus \overline{\mathfrak{lca}}_2(N)$. -/
theorem IsNormal.reg₂_eq_ominus_notLca2Verts {N : DAG V} (hN : N.IsNormal) :
    N.reg₂ = N.ominus N.notLca2Verts := by
  rw [reg₂_def, shortcutFree_eq_self_iff]
  exact hN.ominus_notLca2Verts_isStrongPhylogenetic_and_isNormal.2.2

/-- For a normal network $N$, $N \ominus \overline{\mathfrak{lca}}_2(N)$ is also a network. -/
theorem IsNormal.ominus_notLca2Verts_isNetwork {N : DAG V} (hN : N.IsNormal) (hNet : N.IsNetwork) :
    (N.ominus N.notLca2Verts).IsNetwork := by
  classical
  rw [← hN.reg₂_eq_ominus_notLca2Verts, N.reg₂_isRegular.isNetwork_iff_leaves_mem_clusters,
    N.reg₂_leaves, N.reg₂_clusters]
  let F := N.V.filter (fun w ↦ N.cluster w = N.leaves)
  rcases mem_clusters.mp hNet.isClusterFamily_clusters.2.2.2 with ⟨ρ, hρV, hρC⟩
  have hFne : F.Nonempty := ⟨ρ, mem_filter.mpr ⟨hρV, hρC⟩⟩
  have hMin : ∀ n : ℕ, ∀ m ∈ F, (N.V.filter (fun z ↦ N.Anc z m)).card ≤ n →
      ∃ u ∈ F, u ∉ N.notLca2Verts := by
    intro n
    induction n with
    | zero =>
      intro m hmF hcard
      have hmV := (mem_filter.mp hmF).1
      have hpos : 0 < (N.V.filter (fun z ↦ N.Anc z m)).card :=
        card_pos.mpr ⟨m, mem_filter.mpr ⟨hmV, N.anc_refl hmV⟩⟩
      omega
    | succ n ih =>
      intro m hmF hcard
      by_cases hmW : m ∈ N.notLca2Verts
      · rcases mem_filter.mp hmF with ⟨hmV, hmC⟩
        have hout1 : N.outdeg m = 1 := (hN.mem_notLca2Verts_iff_outdeg_eq_one.mp hmW).2
        rcases card_eq_one.mp hout1 with ⟨c, hc_eq⟩
        have hmc : (m, c) ∈ N.E := mem_outNeighbors.mp (hc_eq ▸ mem_singleton_self c)
        have hcV : c ∈ N.V := N.snd_mem_V hmc
        have hcC : N.cluster c = N.leaves := by
          refine Subset.antisymm (N.cluster_subset_leaves c) fun x hxL ↦ ?_
          have hxm : N.Anc x m := (mem_cluster.mp (hmC.symm ▸ hxL)).2
          have hne_xm : x ≠ m := fun heq ↦ by
            have hx0 : N.outdeg x = 0 := (mem_leaves.mp hxL).2
            rw [heq, hout1] at hx0
            omega
          rcases strictAnc_iff_transGen.mp ⟨hxm, hne_xm⟩ with ⟨_, _, htr⟩
          rcases TransGen.head'_iff.mp htr with ⟨w, hmw, hwx⟩
          have hwc : w = c := mem_singleton.mp (hc_eq ▸ mem_outNeighbors.mpr hmw)
          subst hwc
          exact mem_cluster.mpr ⟨hxL, N.leaves_subset_V hxL, hcV, hwx⟩
        have hssub : N.V.filter (fun z ↦ N.Anc z c) ⊂ N.V.filter (fun z ↦ N.Anc z m) := by
          rw [ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1,
            N.anc_trans (mem_filter.mp hz).2 (N.anc_of_mem_E hmc)⟩, fun heq ↦ ?_⟩
          have hm_in : m ∈ N.V.filter (fun z ↦ N.Anc z c) :=
            heq ▸ mem_filter.mpr ⟨hmV, N.anc_refl hmV⟩
          exact (N.strictAnc_of_mem_E hmc).2
            (N.anc_antisymm (N.anc_of_mem_E hmc) (mem_filter.mp hm_in).2)
        exact ih c (mem_filter.mpr ⟨hcV, hcC⟩)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hssub) hcard))
      · exact ⟨m, hmF, hmW⟩
  obtain ⟨u, huF, huW⟩ := hMin _ hFne.choose hFne.choose_spec le_rfl
  rcases mem_filter.mp huF with ⟨huV, huC⟩
  have huLca : u ∈ N.lca2Verts := by_contra fun h ↦ huW (mem_notLca2Verts.mpr ⟨huV, h⟩)
  exact mem_lca2Clusters.mpr ⟨u, huLca, huC⟩

/-- Let $N$ be a normal DAG (or network). Then $N \ominus \overline{\mathfrak{lca}}_2(N)$ is
strong-phylogenetic and normal (and a network whenever $N$ is a network),
$\overline{\mathfrak{lca}}_2(N) = \{v \in V(N) \mid \mathrm{outdeg}_N(v) = 1\}$, and
$\mathrm{Reg}_2(N) = N \ominus \overline{\mathfrak{lca}}_2(N)$; if $N$ is in addition
phylogenetic, then $\overline{\mathfrak{lca}}_2(N)$ is the set of hybrid vertices in $N$ with
out-degree $1$. -/
theorem ominus_outdeg1_normal [DecidableEq V] {N : DAG V} (hN : N.IsNormal) :
    (N.IsNetwork → (N.ominus N.notLca2Verts).IsNetwork) ∧
    (N.ominus N.notLca2Verts).IsStrongPhylogenetic ∧
    (N.ominus N.notLca2Verts).IsNormal ∧
    N.notLca2Verts = N.V.filter (fun v ↦ N.outdeg v = 1) ∧
    N.reg₂ = N.ominus N.notLca2Verts ∧
    (N.IsPhylogenetic →
      N.notLca2Verts = N.V.filter (fun v ↦ N.IsHybrid v ∧ N.outdeg v = 1)) :=
  ⟨hN.ominus_notLca2Verts_isNetwork,
   hN.ominus_notLca2Verts_isStrongPhylogenetic_and_isNormal.1,
   hN.ominus_notLca2Verts_isStrongPhylogenetic_and_isNormal.2,
   hN.notLca2Verts_eq_filter_outdeg_one,
   hN.reg₂_eq_ominus_notLca2Verts,
   hN.notLca2Verts_eq_hybrids_outdeg_one_of_isPhylogenetic⟩

/-! ### 4. Separated Phylogenetic Normal Networks -/

/-- In a separated phylogenetic normal DAG $N$, a vertex belongs to
$\overline{\mathfrak{lca}}_2(N)$ if and only if it is a hybrid vertex of $N$. -/
theorem IsNormal.mem_notLca2Verts_iff_isHybrid {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated) {v : V} :
    v ∈ N.notLca2Verts ↔ N.IsHybrid v := by
  rw [hN.mem_notLca2Verts_iff_outdeg_eq_one, isHybrid_iff]
  refine ⟨fun ⟨hvV, hout⟩ ↦ ⟨hvV, ?_⟩, fun ⟨hvV, hin⟩ ↦ ⟨hvV, hSep v hvV ⟨hvV, hin⟩⟩⟩
  have hin : ¬ N.indeg v ≤ 1 := fun hle ↦ hP v hvV ⟨hout, hle⟩
  omega

/-- In a separated phylogenetic normal DAG $N$,
$\overline{\mathfrak{lca}}_2(N) = \{v \in V(N) \mid \mathrm{IsHybrid}_N(v)\}$. -/
theorem IsNormal.notLca2Verts_eq_filter_isHybrid [DecidableEq V] {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated) :
    N.notLca2Verts = N.V.filter (fun v ↦ N.IsHybrid v) := by
  ext v
  rw [mem_filter, hN.mem_notLca2Verts_iff_isHybrid hP hSep]
  exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩

/-- In a separated phylogenetic normal DAG $N$, no arc in $E(N)$ has both endpoints in
$\overline{\mathfrak{lca}}_2(N)$: every child $c$ of $u \in \overline{\mathfrak{lca}}_2(N)$ has
$\mathrm{indeg}_N(c) = 1$ and therefore lies in $V(\mathrm{Reg}_2(N)) = \mathfrak{lca}_2(N)$. -/
theorem IsNormal.child_notMem_notLca2Verts_of_mem_notLca2Verts {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated)
    {u c : V} (hu : u ∈ N.notLca2Verts) (huc : (u, c) ∈ N.E) :
    c ∉ N.notLca2Verts := by
  obtain ⟨c₀, huc₀, huniq⟩ := hN.exists_unique_treeChild_of_mem_notLca2Verts hu
  have hcc₀ : c = c₀ := (huniq c).mp huc
  subst hcc₀
  rw [hN.mem_notLca2Verts_iff_isHybrid hP hSep, isHybrid_iff]
  rintro ⟨_, hin⟩
  have h1 : N.indeg c = 1 := huc₀.2
  omega

/-- In a separated phylogenetic normal DAG $N$, every parent $p$ of
$u \in \overline{\mathfrak{lca}}_2(N)$ lies in $V(\mathrm{Reg}_2(N)) = \mathfrak{lca}_2(N)$. -/
theorem IsNormal.parent_notMem_notLca2Verts_of_mem_notLca2Verts {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated)
    {p u : V} (hu : u ∈ N.notLca2Verts) (hpu : (p, u) ∈ N.E) :
    p ∉ N.notLca2Verts :=
  fun hp ↦ hN.child_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep hp hpu hu

/-- Explicit characterization of the arcs of $\mathrm{Reg}_2(N)$ for a separated phylogenetic
normal DAG $N$. -/
theorem IsNormal.mem_reg₂_E_iff_of_isSeparated {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated) {p q : V} :
    (p, q) ∈ N.reg₂.E ↔
      (p ∈ N.V ∧ p ∉ N.notLca2Verts) ∧ (q ∈ N.V ∧ q ∉ N.notLca2Verts) ∧
        ((p, q) ∈ N.E ∨ ∃ u ∈ N.notLca2Verts, (p, u) ∈ N.E ∧ (u, q) ∈ N.E) := by
  have hE : N.reg₂.E = N.ominusArcs N.notLca2Verts := by
    rw [hN.reg₂_eq_ominus_notLca2Verts, ominus_E_of_nonempty N.exists_mem_V_notMem_notLca2Verts]
  rw [hE, mem_ominusArcs]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hw ↦ ?_, ?_⟩
  · cases hw with
    | edge hpq => exact Or.inl hpq
    | @cons _ u _ hpu huW huq =>
      cases huq with
      | edge huq' => exact Or.inr ⟨u, huW, hpu, huq'⟩
      | @cons _ w _ huw hwW _ =>
        exact (hN.child_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep huW huw hwW).elim
  · rintro (hpq | ⟨u, huW, hpu, huq⟩)
    · exact InternalWalkIn.edge hpq
    · exact InternalWalkIn.cons hpu huW (InternalWalkIn.edge huq)

/-- If $u \in \overline{\mathfrak{lca}}_2(N)$ has child $c$ in a separated phylogenetic normal DAG
$N$, then $\mathrm{par}_{\mathrm{Reg}_2(N)}(c) = \mathrm{par}_N(u)$ and $c$ is a hybrid vertex of
$\mathrm{Reg}_2(N)$. -/
theorem IsNormal.reg₂_inNeighbors_eq_of_mem_notLca2Verts {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated)
    {u c : V} (hu : u ∈ N.notLca2Verts) (huc : (u, c) ∈ N.E) :
    N.reg₂.inNeighbors c = N.inNeighbors u ∧ N.reg₂.IsHybrid c := by
  obtain ⟨c₀, huc₀, huniq⟩ := hN.exists_unique_treeChild_of_mem_notLca2Verts hu
  have hcc₀ : c = c₀ := (huniq c).mp huc
  subst hcc₀
  have hcV : c ∈ N.V := N.snd_mem_V huc
  have hcW := hN.child_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep hu huc
  have hInEq : N.reg₂.inNeighbors c = N.inNeighbors u := by
    ext p
    rw [mem_inNeighbors, mem_inNeighbors, hN.mem_reg₂_E_iff_of_isSeparated hP hSep]
    refine ⟨?_, fun hpu ↦ ⟨⟨N.fst_mem_V hpu,
      hN.parent_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep hu hpu⟩,
      ⟨hcV, hcW⟩, Or.inr ⟨u, hu, hpu, huc⟩⟩⟩
    rintro ⟨⟨_, hpW⟩, _, hpc | ⟨u', _, hpu', hu'c⟩⟩
    · exact (hpW (huc₀.parent_eq hpc ▸ hu)).elim
    · rwa [← huc₀.parent_eq hu'c]
  refine ⟨hInEq, ?_⟩
  have hcR : c ∈ N.reg₂.V := N.mem_reg₂_V_iff.mpr
    (by_contra fun hcL ↦ hcW (mem_notLca2Verts.mpr ⟨hcV, hcL⟩))
  have huHyb : N.IsHybrid u := (hN.mem_notLca2Verts_iff_isHybrid hP hSep).mp hu
  rw [isHybrid_iff, indeg_def, hInEq, ← indeg_def]
  exact ⟨hcR, huHyb.2⟩

/-- In a separated phylogenetic normal DAG $N$, a vertex $c \in V(\mathrm{Reg}_2(N))$ is a hybrid
vertex of $\mathrm{Reg}_2(N)$ if and only if $c$ is the child of some vertex
$u \in \overline{\mathfrak{lca}}_2(N)$; moreover, when $c$ is not a hybrid vertex of
$\mathrm{Reg}_2(N)$, $\mathrm{par}_{\mathrm{Reg}_2(N)}(c) = \mathrm{par}_N(c)$. -/
theorem IsNormal.reg₂_isHybrid_iff_exists_parent_notLca2Verts {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated)
    {c : V} (hc : c ∈ N.reg₂.V) :
    (N.reg₂.IsHybrid c ↔ ∃ u ∈ N.notLca2Verts, (u, c) ∈ N.E) ∧
      ((¬ ∃ u ∈ N.notLca2Verts, (u, c) ∈ N.E) → N.reg₂.inNeighbors c = N.inNeighbors c) := by
  have hcL : c ∈ N.lca2Verts := N.mem_reg₂_V_iff.mp hc
  have hcV : c ∈ N.V := N.lca2Verts_subset_V hcL
  have hcW : c ∉ N.notLca2Verts := fun h ↦ (mem_notLca2Verts.mp h).2 hcL
  have hNoPar : (¬ ∃ u ∈ N.notLca2Verts, (u, c) ∈ N.E) →
      N.reg₂.inNeighbors c = N.inNeighbors c := fun hno ↦ by
    ext p
    rw [mem_inNeighbors, mem_inNeighbors, hN.mem_reg₂_E_iff_of_isSeparated hP hSep]
    refine ⟨?_, fun hpc ↦ ⟨⟨N.fst_mem_V hpc, fun hpW ↦ hno ⟨p, hpW, hpc⟩⟩, ⟨hcV, hcW⟩, Or.inl hpc⟩⟩
    rintro ⟨_, _, hpc | ⟨u, huW, _, huc⟩⟩
    · exact hpc
    · exact (hno ⟨u, huW, huc⟩).elim
  refine ⟨⟨fun hHyb ↦ ?_, fun ⟨u, huW, huc⟩ ↦
    (hN.reg₂_inNeighbors_eq_of_mem_notLca2Verts hP hSep huW huc).2⟩, hNoPar⟩
  by_contra hno
  have hInEq := hNoPar hno
  have hcNotHyb : ¬ N.IsHybrid c :=
    fun h ↦ hcW ((hN.mem_notLca2Verts_iff_isHybrid hP hSep).mpr h)
  have hle1 : N.indeg c ≤ 1 := by_contra fun hgt ↦ hcNotHyb ⟨hcV, by omega⟩
  have h2 : 2 ≤ N.reg₂.indeg c := hHyb.2
  rw [indeg_def, hInEq, ← indeg_def] at h2
  omega

private lemma isHybrid_iff_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) (v : G.V) :
    G.IsHybrid v.1 ↔ H.IsHybrid (φ v).1 := by
  classical
  rw [isHybrid_iff, isHybrid_iff, and_iff_right v.2, and_iff_right (φ v).2]
  have hcard : G.indeg v.1 = H.indeg (φ v).1 := by
    rw [indeg_def, indeg_def]
    refine Finset.card_bij (fun u hu ↦ (φ ⟨u, G.fst_mem_V (mem_inNeighbors.mp hu)⟩).1)
      (fun u hu ↦ mem_inNeighbors.mpr ((hadj ⟨u, G.fst_mem_V (mem_inNeighbors.mp hu)⟩ v).mp
        (mem_inNeighbors.mp hu)))
      (fun u₁ hu₁ u₂ hu₂ heq ↦ congrArg (fun z : G.V ↦ z.1) (φ.injective (Subtype.ext heq)))
      (fun w hw ↦ ?_)
    have hwE := mem_inNeighbors.mp hw
    let u₀ : G.V := φ.symm ⟨w, H.fst_mem_V hwE⟩
    have hφu : φ u₀ = ⟨w, H.fst_mem_V hwE⟩ := Equiv.apply_symm_apply φ _
    exact ⟨u₀.1, mem_inNeighbors.mpr ((hadj u₀ v).mpr (hφu.symm ▸ hwE)), congrArg Subtype.val hφu⟩
  rw [hcard]

private lemma IsNormal.notLca2Verts_child_parent_correspondence {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated) :
    (∀ {x : V}, x ∈ N.V → (x ∈ N.reg₂.V ↔ x ∉ N.notLca2Verts)) ∧
    (∀ u ∈ N.notLca2Verts,
      ∃ c : N.reg₂.V, N.TreeEdge u c.1 ∧ N.reg₂.IsHybrid c.1 ∧ ∀ w, (u, w) ∈ N.E ↔ w = c.1) ∧
    (∀ (c : N.reg₂.V), N.reg₂.IsHybrid c.1 →
      ∃ u ∈ N.notLca2Verts, (u, c.1) ∈ N.E ∧ ∀ u', (u', c.1) ∈ N.E → u' = u) := by
  have hRegV : ∀ {x : V}, x ∈ N.V → (x ∈ N.reg₂.V ↔ x ∉ N.notLca2Verts) := fun {_} _ ↦ by
    rw [N.mem_reg₂_V_iff, mem_notLca2Verts]
    tauto
  have hChild : ∀ u ∈ N.notLca2Verts,
      ∃ c : N.reg₂.V, N.TreeEdge u c.1 ∧ N.reg₂.IsHybrid c.1 ∧ ∀ w, (u, w) ∈ N.E ↔ w = c.1 :=
    fun u hu ↦ by
      obtain ⟨c₀, huc₀, huniq⟩ := hN.exists_unique_treeChild_of_mem_notLca2Verts hu
      have hc₀R : c₀ ∈ N.reg₂.V := (hRegV (N.snd_mem_V huc₀.1)).mpr
        (hN.child_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep hu huc₀.1)
      exact ⟨⟨c₀, hc₀R⟩, huc₀,
        (hN.reg₂_inNeighbors_eq_of_mem_notLca2Verts hP hSep hu huc₀.1).2, huniq⟩
  refine ⟨hRegV, hChild, fun c hcHyb ↦ ?_⟩
  obtain ⟨u, huW, huc⟩ :=
    (hN.reg₂_isHybrid_iff_exists_parent_notLca2Verts hP hSep c.2).1.mp hcHyb
  obtain ⟨c', huc', _, huniq⟩ := hChild u huW
  have hcc' : c.1 = c'.1 := (huniq c.1).mp huc
  exact ⟨u, huW, huc, fun u' hu'c ↦ huc'.parent_eq (hcc' ▸ hu'c)⟩

/-- If $G$ and $H$ are separated phylogenetic normal DAGs and $\mathrm{Reg}_2(G) \simeq
\mathrm{Reg}_2(H)$, then $G \simeq H$. -/
theorem iso_of_reg₂_iso_of_isSeparated_of_isPhylogenetic_of_isNormal {G H : DAG V}
    (hNG : G.IsNormal) (hPG : G.IsPhylogenetic) (hSepG : G.IsSeparated)
    (hNH : H.IsNormal) (hPH : H.IsPhylogenetic) (hSepH : H.IsSeparated)
    (hIso : G.reg₂.Iso H.reg₂) :
    G.Iso H := by
  classical
  rcases hIso with ⟨hleaves_reg, φ, hadj, hfix⟩
  have hleaves : G.leaves = H.leaves := by
    rwa [G.reg₂_leaves, H.reg₂_leaves] at hleaves_reg
  rcases hNG.notLca2Verts_child_parent_correspondence hPG hSepG with ⟨hRegV_G, hChildG, hParG⟩
  rcases hNH.notLca2Verts_child_parent_correspondence hPH hSepH with ⟨hRegV_H, hChildH, hParH⟩
  have hHybφ : ∀ c : G.reg₂.V, G.reg₂.IsHybrid c.1 ↔ H.reg₂.IsHybrid (φ c).1 :=
    isHybrid_iff_of_equiv φ hadj
  have hMapW_G : ∀ u ∈ G.notLca2Verts,
      ∃ v ∈ H.notLca2Verts, ∀ c : G.reg₂.V, (u, c.1) ∈ G.E ↔ (v, (φ c).1) ∈ H.E :=
    fun u huW ↦ by
      obtain ⟨c₀, _, hHyb₀, huniq₀⟩ := hChildG u huW
      obtain ⟨v, hvW, hvc₀, _⟩ := hParH (φ c₀) ((hHybφ c₀).mp hHyb₀)
      obtain ⟨c₁, _, _, huniq₁⟩ := hChildH v hvW
      have hc₁_eq : (φ c₀).1 = c₁.1 := (huniq₁ (φ c₀).1).mp hvc₀
      refine ⟨v, hvW, fun c ↦ ?_⟩
      rw [huniq₀ c.1, huniq₁ (φ c).1, ← hc₁_eq]
      exact ⟨fun h ↦ congrArg (fun z : G.reg₂.V ↦ (φ z).1) (Subtype.ext h),
        fun h ↦ congrArg (fun z : G.reg₂.V ↦ z.1) (φ.injective (Subtype.ext h))⟩
  let toFun : G.V → H.V := fun x ↦
    if hxR : x.1 ∈ G.reg₂.V then
      ⟨(φ ⟨x.1, hxR⟩).1, H.lca2Verts_subset_V (H.mem_reg₂_V_iff.mp (φ ⟨x.1, hxR⟩).2)⟩
    else
      have hxW : x.1 ∈ G.notLca2Verts := (hRegV_G x.2).not_left.mp hxR
      ⟨(hMapW_G x.1 hxW).choose, (mem_notLca2Verts.mp (hMapW_G x.1 hxW).choose_spec.1).1⟩
  have htoFun_reg : ∀ (x : G.V) (hxR : x.1 ∈ G.reg₂.V),
      (toFun x).1 = (φ ⟨x.1, hxR⟩).1 ∧ (toFun x).1 ∈ H.reg₂.V := fun x hxR ↦ by
    dsimp only [toFun]; split_ifs; exact ⟨rfl, (φ ⟨x.1, hxR⟩).2⟩
  have htoFun_not : ∀ (x : G.V) (hxW : x.1 ∈ G.notLca2Verts),
      (toFun x).1 ∈ H.notLca2Verts ∧
        ∀ c : G.reg₂.V, (x.1, c.1) ∈ G.E ↔ ((toFun x).1, (φ c).1) ∈ H.E := fun x hxW ↦ by
    have hxR : x.1 ∉ G.reg₂.V := (hRegV_G x.2).not.mpr (not_not.mpr hxW)
    dsimp only [toFun]; split_ifs; exact (hMapW_G x.1 hxW).choose_spec
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x₁ x₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · have hval : (toFun x₁).1 = (toFun x₂).1 := congrArg Subtype.val hEq
      by_cases hx₁R : x₁.1 ∈ G.reg₂.V
      · rcases htoFun_reg x₁ hx₁R with ⟨h1, h1R⟩
        by_cases hx₂R : x₂.1 ∈ G.reg₂.V
        · rcases htoFun_reg x₂ hx₂R with ⟨h2, _⟩
          have hφ_eq : φ ⟨x₁.1, hx₁R⟩ = φ ⟨x₂.1, hx₂R⟩ :=
            Subtype.ext (h1.symm.trans (hval.trans h2))
          exact Subtype.ext (congrArg (fun z : G.reg₂.V ↦ z.1) (φ.injective hφ_eq))
        · have hx₂W : x₂.1 ∈ G.notLca2Verts := (hRegV_G x₂.2).not_left.mp hx₂R
          exact ((hRegV_H (toFun x₁).2).mp h1R (hval.symm ▸ (htoFun_not x₂ hx₂W).1)).elim
      · have hx₁W : x₁.1 ∈ G.notLca2Verts := (hRegV_G x₁.2).not_left.mp hx₁R
        rcases htoFun_not x₁ hx₁W with ⟨h1W, h1E⟩
        by_cases hx₂R : x₂.1 ∈ G.reg₂.V
        · exact ((hRegV_H (toFun x₂).2).mp (htoFun_reg x₂ hx₂R).2 (hval ▸ h1W)).elim
        · have hx₂W : x₂.1 ∈ G.notLca2Verts := (hRegV_G x₂.2).not_left.mp hx₂R
          obtain ⟨c, huc, _, _⟩ := hChildG x₁.1 hx₁W
          exact Subtype.ext
            (huc.parent_eq (((htoFun_not x₂ hx₂W).2 c).mpr (hval ▸ (h1E c).mp huc.1))).symm
    · by_cases hyR : y.1 ∈ H.reg₂.V
      · let x₀ : G.reg₂.V := φ.symm ⟨y.1, hyR⟩
        have hφx : φ x₀ = ⟨y.1, hyR⟩ := Equiv.apply_symm_apply φ ⟨y.1, hyR⟩
        let x : G.V := ⟨x₀.1, G.lca2Verts_subset_V (G.mem_reg₂_V_iff.mp x₀.2)⟩
        refine ⟨x, Subtype.ext ?_⟩
        rw [(htoFun_reg x x₀.2).1, hφx]
      · have hyW : y.1 ∈ H.notLca2Verts := (hRegV_H y.2).not_left.mp hyR
        obtain ⟨cH, hycH, hHybH, _⟩ := hChildH y.1 hyW
        let cG : G.reg₂.V := φ.symm cH
        have hφc : φ cG = cH := Equiv.apply_symm_apply φ cH
        obtain ⟨u, huW, hucG, _⟩ := hParG cG ((hHybφ cG).mpr (hφc.symm ▸ hHybH))
        let x : G.V := ⟨u, (mem_notLca2Verts.mp huW).1⟩
        refine ⟨x, Subtype.ext (hycH.parent_eq ?_)⟩
        rw [← hφc]
        exact ((htoFun_not x huW).2 cG).mp hucG
  let ψ : G.V ≃ H.V := Equiv.ofBijective toFun hbij
  have hadj_ψ : ∀ x y : G.V, (x.1, y.1) ∈ G.E ↔ ((ψ x).1, (ψ y).1) ∈ H.E := fun x y ↦ by
    simp only [ψ, Equiv.ofBijective_apply]
    by_cases hxR : x.1 ∈ G.reg₂.V
    · rcases htoFun_reg x hxR with ⟨hx_eq, hx_inR⟩
      by_cases hyR : y.1 ∈ G.reg₂.V
      · rcases htoFun_reg y hyR with ⟨hy_eq, _⟩
        rw [hx_eq, hy_eq]
        by_cases hHyb : G.reg₂.IsHybrid y.1
        · obtain ⟨uG, huGW, _, huniqG⟩ := hParG ⟨y.1, hyR⟩ hHyb
          obtain ⟨uH, huHW, _, huniqH⟩ := hParH (φ ⟨y.1, hyR⟩) ((hHybφ ⟨y.1, hyR⟩).mp hHyb)
          exact iff_of_false
            (fun hxy ↦ (hRegV_G x.2).mp hxR (huniqG x.1 hxy ▸ huGW))
            (fun hxy ↦ (hRegV_H (toFun x).2).mp hx_inR
              (hx_eq.symm ▸ huniqH (φ ⟨x.1, hxR⟩).1 hxy ▸ huHW))
        · have hHyb' : ¬ H.reg₂.IsHybrid (φ ⟨y.1, hyR⟩).1 :=
            fun h ↦ hHyb ((hHybφ ⟨y.1, hyR⟩).mpr h)
          have hGIff := hNG.reg₂_isHybrid_iff_exists_parent_notLca2Verts hPG hSepG hyR
          have hHIff := hNH.reg₂_isHybrid_iff_exists_parent_notLca2Verts
            hPH hSepH (φ ⟨y.1, hyR⟩).2
          have hInG := hGIff.2 (fun h ↦ hHyb (hGIff.1.mpr h))
          have hInH := hHIff.2 (fun h ↦ hHyb' (hHIff.1.mpr h))
          rw [← mem_inNeighbors, ← hInG, mem_inNeighbors,
            ← mem_inNeighbors (G := H), ← hInH, mem_inNeighbors]
          exact hadj ⟨x.1, hxR⟩ ⟨y.1, hyR⟩
      · have hyW : y.1 ∈ G.notLca2Verts := (hRegV_G y.2).not_left.mp hyR
        rcases htoFun_not y hyW with ⟨hy_inW, hy_child⟩
        obtain ⟨cG, hycG, _, _⟩ := hChildG y.1 hyW
        have hycH : ((toFun y).1, (φ cG).1) ∈ H.E := (hy_child cG).mp hycG.1
        rw [hx_eq, ← mem_inNeighbors,
          ← (hNG.reg₂_inNeighbors_eq_of_mem_notLca2Verts hPG hSepG hyW hycG.1).1, mem_inNeighbors,
          ← mem_inNeighbors (G := H),
          ← (hNH.reg₂_inNeighbors_eq_of_mem_notLca2Verts hPH hSepH hy_inW hycH).1, mem_inNeighbors]
        exact hadj ⟨x.1, hxR⟩ cG
    · have hxW : x.1 ∈ G.notLca2Verts := (hRegV_G x.2).not_left.mp hxR
      rcases htoFun_not x hxW with ⟨hx_inW, hx_child⟩
      by_cases hyR : y.1 ∈ G.reg₂.V
      · rw [(htoFun_reg y hyR).1]
        exact hx_child ⟨y.1, hyR⟩
      · have hyW : y.1 ∈ G.notLca2Verts := (hRegV_G y.2).not_left.mp hyR
        exact iff_of_false
          (fun hxy ↦ hNG.child_notMem_notLca2Verts_of_mem_notLca2Verts hPG hSepG hxW hxy hyW)
          (fun hxy ↦ hNH.child_notMem_notLca2Verts_of_mem_notLca2Verts hPH hSepH
            hx_inW hxy (htoFun_not y hyW).1)
  refine ⟨hleaves, ψ, hadj_ψ, fun x hxL ↦ ?_⟩
  simp only [ψ, Equiv.ofBijective_apply]
  have hxR : x.1 ∈ G.reg₂.V := G.mem_reg₂_V_iff.mpr (G.leaves_subset_lca2Verts hxL)
  rw [(htoFun_reg x hxR).1]
  exact hfix ⟨x.1, hxR⟩ (G.reg₂_leaves.symm ▸ hxL)

/-- Canonical hybrid-reinsertion operator: given a DAG $K$ on $W$, insert one separated
hybrid vertex `Sum.inr c` directly above each hybrid vertex `Sum.inl c` of $K$, redirecting
every incoming arc $(p, c) \in E(K)$ to $(\mathrm{inl}(p), \mathrm{inr}(c))$ and adding
$(\mathrm{inr}(c), \mathrm{inl}(c))$. -/
noncomputable def reinsertSeparatedHybrids {W : Type*} (K : DAG W) : DAG (W ⊕ W) where
  V := by
    classical
    exact K.V.image Sum.inl ∪ (K.V.filter (fun c ↦ K.IsHybrid c)).image Sum.inr
  E := by
    classical
    exact (K.E.filter (fun e ↦ ¬ K.IsHybrid e.2)).image (fun e ↦ (Sum.inl e.1, Sum.inl e.2)) ∪
      ((K.E.filter (fun e ↦ K.IsHybrid e.2)).image (fun e ↦ (Sum.inl e.1, Sum.inr e.2)) ∪
        (K.V.filter (fun c ↦ K.IsHybrid c)).image (fun c ↦ (Sum.inr c, Sum.inl c)))
  v_nonempty := by
    classical
    rcases K.v_nonempty with ⟨v, hv⟩
    exact ⟨Sum.inl v, mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)⟩
  edges_valid := by
    classical
    intro e he
    rcases mem_union.mp he with h1 | h23
    · rcases mem_image.mp h1 with ⟨⟨p, q⟩, hpq, rfl⟩
      rcases K.edges_valid _ (mem_filter.mp hpq).1 with ⟨hp, hq⟩
      exact ⟨mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩),
        mem_union_left _ (mem_image.mpr ⟨q, hq, rfl⟩)⟩
    · rcases mem_union.mp h23 with h2 | h3
      · rcases mem_image.mp h2 with ⟨⟨p, c⟩, hpc, rfl⟩
        rcases mem_filter.mp hpc with ⟨hpcE, hcH⟩
        exact ⟨mem_union_left _ (mem_image.mpr ⟨p, K.fst_mem_V hpcE, rfl⟩),
          mem_union_right _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨K.snd_mem_V hpcE, hcH⟩, rfl⟩)⟩
      · rcases mem_image.mp h3 with ⟨c, hc, rfl⟩
        rcases mem_filter.mp hc with ⟨hcV, hcH⟩
        exact ⟨mem_union_right _ (mem_image.mpr ⟨c, mem_filter.mpr ⟨hcV, hcH⟩, rfl⟩),
          mem_union_left _ (mem_image.mpr ⟨c, hcV, rfl⟩)⟩
  acyclic := by
    classical
    let proj : W ⊕ W → W := fun z ↦ match z with | Sum.inl w => w | Sum.inr w => w
    have hstep : ∀ a b,
        (a, b) ∈ ((K.E.filter (fun e ↦ ¬ K.IsHybrid e.2)).image
            (fun e ↦ (Sum.inl e.1, Sum.inl e.2)) ∪
          ((K.E.filter (fun e ↦ K.IsHybrid e.2)).image (fun e ↦ (Sum.inl e.1, Sum.inr e.2)) ∪
            (K.V.filter (fun c ↦ K.IsHybrid c)).image (fun c ↦ (Sum.inr c, Sum.inl c)))) →
        (proj a, proj b) ∈ K.E ∨ (∃ c, a = Sum.inr c ∧ b = Sum.inl c) := by
      intro a b hab
      rcases mem_union.mp hab with h1 | h23
      · rcases mem_image.mp h1 with ⟨⟨p, q⟩, hpq, hEq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
        exact Or.inl (mem_filter.mp hpq).1
      · rcases mem_union.mp h23 with h2 | h3
        · rcases mem_image.mp h2 with ⟨⟨p, c⟩, hpc, hEq⟩
          rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
          exact Or.inl (mem_filter.mp hpc).1
        · rcases mem_image.mp h3 with ⟨c, _, hEq⟩
          rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
          exact Or.inr ⟨c, rfl, rfl⟩
    have hwalk : ∀ a b,
        TransGen (fun x y ↦ (x, y) ∈
          ((K.E.filter (fun e ↦ ¬ K.IsHybrid e.2)).image
              (fun e ↦ (Sum.inl e.1, Sum.inl e.2)) ∪
            ((K.E.filter (fun e ↦ K.IsHybrid e.2)).image (fun e ↦ (Sum.inl e.1, Sum.inr e.2)) ∪
              (K.V.filter (fun c ↦ K.IsHybrid c)).image (fun c ↦ (Sum.inr c, Sum.inl c))))) a b →
        TransGen (fun u w ↦ (u, w) ∈ K.E) (proj a) (proj b) ∨
          (∃ c, a = Sum.inr c ∧ b = Sum.inl c) := by
      intro a b htr
      induction htr with
      | @single y hab =>
        rcases hstep a y hab with hE | hC
        · exact Or.inl (TransGen.single hE)
        · exact Or.inr hC
      | @tail x y hab hbc ih =>
        rcases ih with htr1 | ⟨c, rfl, rfl⟩
        · rcases hstep x y hbc with hE | ⟨c, rfl, rfl⟩
          · exact Or.inl (htr1.tail hE)
          · exact Or.inl htr1
        · rcases hstep (Sum.inl c) y hbc with hE | ⟨d, hEq, _⟩
          · exact Or.inl (TransGen.single hE)
          · cases hEq
    intro v _ htr
    rcases hwalk v v htr with hK | ⟨c, hv1, hv2⟩
    · exact K.acyclic (proj v) (by
        rcases TransGen.head'_iff.mp hK with ⟨w, hvw, _⟩
        exact K.fst_mem_V hvw) hK
    · rw [hv1] at hv2; cases hv2

theorem card_reinsertSeparatedHybrids_V_le {W : Type*} (K : DAG W) :
    (reinsertSeparatedHybrids K).V.card ≤ 2 * K.V.card := by
  classical
  change (K.V.image Sum.inl ∪ (K.V.filter (fun c ↦ K.IsHybrid c)).image Sum.inr).card ≤ _
  have h1 : (K.V.image (Sum.inl : W → W ⊕ W)).card ≤ K.V.card := card_image_le
  have h2 : ((K.V.filter (fun c ↦ K.IsHybrid c)).image (Sum.inr : W → W ⊕ W)).card ≤ K.V.card :=
    card_image_le.trans (card_filter_le _ _)
  exact (card_union_le _ _).trans (by omega)

theorem card_reinsertSeparatedHybrids_E_le {W : Type*} (K : DAG W) :
    (reinsertSeparatedHybrids K).E.card ≤ K.E.card + K.V.card := by
  classical
  dsimp only [reinsertSeparatedHybrids]
  let f : W × W → (W ⊕ W) × (W ⊕ W) := fun e ↦
    if K.IsHybrid e.2 then (Sum.inl e.1, Sum.inr e.2) else (Sum.inl e.1, Sum.inl e.2)
  have h12 : (K.E.filter (fun e ↦ ¬ K.IsHybrid e.2)).image
        (fun e : W × W ↦ ((Sum.inl e.1 : W ⊕ W), (Sum.inl e.2 : W ⊕ W))) ∪
      (K.E.filter (fun e ↦ K.IsHybrid e.2)).image
        (fun e : W × W ↦ ((Sum.inl e.1 : W ⊕ W), (Sum.inr e.2 : W ⊕ W))) ⊆ K.E.image f := by
    intro x hx
    rcases mem_union.mp hx with h1 | h2
    · rcases mem_image.mp h1 with ⟨e, he, rfl⟩
      rcases mem_filter.mp he with ⟨heE, hnh⟩
      exact mem_image.mpr ⟨e, heE, by simp [f, hnh]⟩
    · rcases mem_image.mp h2 with ⟨e, he, rfl⟩
      rcases mem_filter.mp he with ⟨heE, hh⟩
      exact mem_image.mpr ⟨e, heE, by simp [f, hh]⟩
  have hc12 : ((K.E.filter (fun e ↦ ¬ K.IsHybrid e.2)).image
        (fun e : W × W ↦ ((Sum.inl e.1 : W ⊕ W), (Sum.inl e.2 : W ⊕ W))) ∪
      (K.E.filter (fun e ↦ K.IsHybrid e.2)).image
        (fun e : W × W ↦ ((Sum.inl e.1 : W ⊕ W), (Sum.inr e.2 : W ⊕ W)))).card ≤ K.E.card :=
    (card_le_card h12).trans card_image_le
  have h3 : ((K.V.filter (fun c ↦ K.IsHybrid c)).image
      (fun c : W ↦ ((Sum.inr c : W ⊕ W), (Sum.inl c : W ⊕ W)))).card ≤ K.V.card :=
    card_image_le.trans (card_filter_le _ _)
  rw [← union_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add hc12 h3)

private lemma mem_reinsertSeparatedHybrids_V_inl {W : Type*} (K : DAG W) (w : W) :
    Sum.inl w ∈ (reinsertSeparatedHybrids K).V ↔ w ∈ K.V := by
  classical
  change Sum.inl w ∈ K.V.image Sum.inl ∪ (K.V.filter (fun c ↦ K.IsHybrid c)).image Sum.inr ↔ _
  rw [mem_union, mem_image, mem_image]
  exact ⟨fun h ↦ h.elim (fun ⟨u, hu, hEq⟩ ↦ Sum.inl.inj hEq ▸ hu) (fun ⟨_, _, hEq⟩ ↦ by cases hEq),
    fun hw ↦ Or.inl ⟨w, hw, rfl⟩⟩

private lemma mem_reinsertSeparatedHybrids_V_inr {W : Type*} (K : DAG W) (w : W) :
    Sum.inr w ∈ (reinsertSeparatedHybrids K).V ↔ w ∈ K.V ∧ K.IsHybrid w := by
  classical
  change Sum.inr w ∈ K.V.image Sum.inl ∪ (K.V.filter (fun c ↦ K.IsHybrid c)).image Sum.inr ↔ _
  rw [mem_union, mem_image, mem_image]
  refine ⟨fun h ↦ ?_, fun ⟨hw, hH⟩ ↦ Or.inr ⟨w, mem_filter.mpr ⟨hw, hH⟩, rfl⟩⟩
  rcases h with ⟨_, _, hEq⟩ | ⟨c, hc, hEq⟩
  · cases hEq
  · cases hEq; exact mem_filter.mp hc

private lemma mem_reinsertSeparatedHybrids_E_inl_inl {W : Type*} (K : DAG W) (p q : W) :
    (Sum.inl p, Sum.inl q) ∈ (reinsertSeparatedHybrids K).E ↔ (p, q) ∈ K.E ∧ ¬ K.IsHybrid q := by
  classical
  dsimp only [reinsertSeparatedHybrids]
  refine ⟨fun h ↦ ?_, fun ⟨hpq, hq⟩ ↦
    mem_union_left _ (mem_image.mpr ⟨(p, q), mem_filter.mpr ⟨hpq, hq⟩, rfl⟩)⟩
  rcases mem_union.mp h with h1 | h23
  · rcases mem_image.mp h1 with ⟨⟨a, b⟩, hab, hEq⟩
    rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨h1', h2'⟩
    have ha : a = p := Sum.inl.inj h1'; have hb : b = q := Sum.inl.inj h2'; subst ha hb
    exact mem_filter.mp hab
  · rcases mem_union.mp h23 with h2 | h3
    · rcases mem_image.mp h2 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
    · rcases mem_image.mp h3 with ⟨_, _, hEq⟩; cases hEq

private lemma mem_reinsertSeparatedHybrids_E_inl_inr {W : Type*} (K : DAG W) (p c : W) :
    (Sum.inl p, Sum.inr c) ∈ (reinsertSeparatedHybrids K).E ↔ (p, c) ∈ K.E ∧ K.IsHybrid c := by
  classical
  dsimp only [reinsertSeparatedHybrids]
  refine ⟨fun h ↦ ?_, fun ⟨hpc, hc⟩ ↦
    mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(p, c), mem_filter.mpr ⟨hpc, hc⟩, rfl⟩))⟩
  rcases mem_union.mp h with h1 | h23
  · rcases mem_image.mp h1 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
  · rcases mem_union.mp h23 with h2 | h3
    · rcases mem_image.mp h2 with ⟨⟨a, b⟩, hab, hEq⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨h1', h2'⟩
      have ha : a = p := Sum.inl.inj h1'; have hb : b = c := Sum.inr.inj h2'; subst ha hb
      exact mem_filter.mp hab
    · rcases mem_image.mp h3 with ⟨_, _, hEq⟩; cases hEq

private lemma mem_reinsertSeparatedHybrids_E_inr_inl {W : Type*} (K : DAG W) (c q : W) :
    (Sum.inr c, Sum.inl q) ∈ (reinsertSeparatedHybrids K).E ↔
      c = q ∧ c ∈ K.V ∧ K.IsHybrid c := by
  classical
  dsimp only [reinsertSeparatedHybrids]
  refine ⟨fun h ↦ ?_, fun ⟨hcq, hcV, hcH⟩ ↦
    mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨c, mem_filter.mpr ⟨hcV, hcH⟩, hcq ▸ rfl⟩))⟩
  rcases mem_union.mp h with h1 | h23
  · rcases mem_image.mp h1 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
  · rcases mem_union.mp h23 with h2 | h3
    · rcases mem_image.mp h2 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
    · rcases mem_image.mp h3 with ⟨d, hd, hEq⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨h1', h2'⟩
      have hd1 : d = c := Sum.inr.inj h1'; have hd2 : d = q := Sum.inl.inj h2'; subst hd1
      exact ⟨hd2, mem_filter.mp hd⟩

private lemma notMem_reinsertSeparatedHybrids_E_inr_inr {W : Type*} (K : DAG W) (c d : W) :
    (Sum.inr c, Sum.inr d) ∉ (reinsertSeparatedHybrids K).E := by
  classical
  dsimp only [reinsertSeparatedHybrids]
  intro h
  rcases mem_union.mp h with h1 | h23
  · rcases mem_image.mp h1 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
  · rcases mem_union.mp h23 with h2 | h3
    · rcases mem_image.mp h2 with ⟨⟨_, _⟩, _, hEq⟩; cases hEq
    · rcases mem_image.mp h3 with ⟨_, _, hEq⟩; cases hEq

/-- If $N$ is a separated phylogenetic normal DAG and $\mathrm{Reg}_2(N)$ is leaf-map isomorphic
to $K$ along $\iota$, then $N$ is leaf-map isomorphic to `reinsertSeparatedHybrids K` along
`fun x ↦ Sum.inl (ι x)`. -/
theorem IsNormal.leafMapIso_reinsertSeparatedHybrids {W : Type*} {N : DAG V} {K : DAG W}
    {ι : V → W} (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated)
    (hK : N.reg₂.LeafMapIso K ι) :
    N.LeafMapIso (reinsertSeparatedHybrids K) (fun x ↦ Sum.inl (ι x)) := by
  classical
  let K' := reinsertSeparatedHybrids K
  rcases hK with ⟨hLK, φ, hadj, hfix⟩
  rcases hN.notLca2Verts_child_parent_correspondence hP hSep with ⟨hRegV, hChild, hPar⟩
  have hHybφ : ∀ c : N.reg₂.V, N.reg₂.IsHybrid c.1 ↔ K.IsHybrid (φ c).1 :=
    isHybrid_iff_of_equiv φ hadj
  have hK'V_inl := mem_reinsertSeparatedHybrids_V_inl K
  have hK'V_inr := mem_reinsertSeparatedHybrids_V_inr K
  have hK'E_inl_inl := mem_reinsertSeparatedHybrids_E_inl_inl K
  have hK'E_inl_inr := mem_reinsertSeparatedHybrids_E_inl_inr K
  have hK'E_inr_inl := mem_reinsertSeparatedHybrids_E_inr_inl K
  have hK'E_inr_inr := notMem_reinsertSeparatedHybrids_E_inr_inr K
  have hLeaves : ∀ z, z ∈ K'.leaves ↔ ∃ x ∈ N.leaves, Sum.inl (ι x) = z := by
    intro z
    rw [mem_leaves, isLeaf_iff]
    cases z with
    | inl w =>
      simp only [Sum.inl.injEq]
      rw [hK'V_inl, ← N.reg₂_leaves, ← hLK w, mem_leaves, isLeaf_iff]
      refine ⟨fun ⟨hwV, hno⟩ ↦ ⟨hwV, fun u hwu ↦ ?_⟩, fun ⟨hwV, hno⟩ ↦ ⟨hwV, fun y hwy ↦ ?_⟩⟩
      · by_cases huH : K.IsHybrid u
        · exact hno (Sum.inr u) ((hK'E_inl_inr w u).mpr ⟨hwu, huH⟩)
        · exact hno (Sum.inl u) ((hK'E_inl_inl w u).mpr ⟨hwu, huH⟩)
      · cases y with
        | inl u => exact hno u ((hK'E_inl_inl w u).mp hwy).1
        | inr u => exact hno u ((hK'E_inl_inr w u).mp hwy).1
    | inr c =>
      refine ⟨fun ⟨hcV, hno⟩ ↦ ?_, fun ⟨_, _, hEq⟩ ↦ by cases hEq⟩
      rcases (hK'V_inr c).mp hcV with ⟨hcKV, hcH⟩
      exact (hno (Sum.inl c) ((hK'E_inr_inl c c).mpr ⟨rfl, hcKV, hcH⟩)).elim
  let toFun : N.V → K'.V := fun x ↦
    if hxR : x.1 ∈ N.reg₂.V then
      ⟨Sum.inl (φ ⟨x.1, hxR⟩).1, (hK'V_inl _).mpr (φ ⟨x.1, hxR⟩).2⟩
    else
      have hxW : x.1 ∈ N.notLca2Verts := (hRegV x.2).not_left.mp hxR
      let c := (hChild x.1 hxW).choose
      have hcHyb : K.IsHybrid (φ c).1 := (hHybφ c).mp (hChild x.1 hxW).choose_spec.2.1
      ⟨Sum.inr (φ c).1, (hK'V_inr _).mpr ⟨(φ c).2, hcHyb⟩⟩
  have htoFun_reg : ∀ (x : N.V) (hxR : x.1 ∈ N.reg₂.V),
      (toFun x).1 = Sum.inl (φ ⟨x.1, hxR⟩).1 := fun x hxR ↦ by
    dsimp only [toFun]; split_ifs; rfl
  have htoFun_not : ∀ (x : N.V) (hxW : x.1 ∈ N.notLca2Verts),
      ∃ c : N.reg₂.V, (toFun x).1 = Sum.inr (φ c).1 ∧
        N.TreeEdge x.1 c.1 ∧ N.reg₂.IsHybrid c.1 ∧ ∀ w, (x.1, w) ∈ N.E ↔ w = c.1 := fun x hxW ↦ by
    have hxR : x.1 ∉ N.reg₂.V := (hRegV x.2).not.mpr (not_not.mpr hxW)
    dsimp only [toFun]; split_ifs
    exact ⟨(hChild x.1 hxW).choose, rfl, (hChild x.1 hxW).choose_spec⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x₁ x₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · have hval : (toFun x₁).1 = (toFun x₂).1 := congrArg Subtype.val hEq
      by_cases hx₁R : x₁.1 ∈ N.reg₂.V
      · by_cases hx₂R : x₂.1 ∈ N.reg₂.V
        · rw [htoFun_reg x₁ hx₁R, htoFun_reg x₂ hx₂R] at hval
          have hφ_eq : φ ⟨x₁.1, hx₁R⟩ = φ ⟨x₂.1, hx₂R⟩ := Subtype.ext (Sum.inl.inj hval)
          exact Subtype.ext (congrArg (fun z : N.reg₂.V ↦ z.1) (φ.injective hφ_eq))
        · have hx₂W : x₂.1 ∈ N.notLca2Verts := (hRegV x₂.2).not_left.mp hx₂R
          rcases htoFun_not x₂ hx₂W with ⟨_, h2, _⟩
          rw [htoFun_reg x₁ hx₁R, h2] at hval; cases hval
      · have hx₁W : x₁.1 ∈ N.notLca2Verts := (hRegV x₁.2).not_left.mp hx₁R
        rcases htoFun_not x₁ hx₁W with ⟨c₁, h1, htree₁, _, _⟩
        by_cases hx₂R : x₂.1 ∈ N.reg₂.V
        · rw [h1, htoFun_reg x₂ hx₂R] at hval; cases hval
        · have hx₂W : x₂.1 ∈ N.notLca2Verts := (hRegV x₂.2).not_left.mp hx₂R
          rcases htoFun_not x₂ hx₂W with ⟨c₂, h2, htree₂, _, _⟩
          rw [h1, h2] at hval
          have hc_eq : c₁ = c₂ := φ.injective (Subtype.ext (Sum.inr.inj hval))
          subst hc_eq
          exact Subtype.ext (htree₁.parent_eq htree₂.1).symm
    · cases hy1 : y.1 with
      | inl w =>
        have hwV : w ∈ K.V := (hK'V_inl w).mp (hy1 ▸ y.2)
        let x₀ : N.reg₂.V := φ.symm ⟨w, hwV⟩
        have hφx : φ x₀ = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
        let x : N.V := ⟨x₀.1, N.lca2Verts_subset_V (N.mem_reg₂_V_iff.mp x₀.2)⟩
        refine ⟨x, Subtype.ext ?_⟩
        rw [htoFun_reg x x₀.2, hφx, hy1]
      | inr w =>
        rcases (hK'V_inr w).mp (hy1 ▸ y.2) with ⟨hwV, hwH⟩
        let cN : N.reg₂.V := φ.symm ⟨w, hwV⟩
        have hφc : φ cN = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
        obtain ⟨u, huW, hucN, _⟩ := hPar cN ((hHybφ cN).mpr (hφc.symm ▸ hwH))
        let x : N.V := ⟨u, (mem_notLca2Verts.mp huW).1⟩
        rcases htoFun_not x huW with ⟨c', hc', _, _, huniq'⟩
        have hc'_eq : c' = cN := Subtype.ext ((huniq' cN.1).mp hucN).symm
        refine ⟨x, Subtype.ext ?_⟩
        rw [hc', hc'_eq, hφc, hy1]
  let ψ : N.V ≃ K'.V := Equiv.ofBijective toFun hbij
  have hadj_ψ : ∀ x y : N.V, (x.1, y.1) ∈ N.E ↔ ((ψ x).1, (ψ y).1) ∈ K'.E := fun x y ↦ by
    simp only [ψ, Equiv.ofBijective_apply]
    by_cases hxR : x.1 ∈ N.reg₂.V
    · rw [htoFun_reg x hxR]
      by_cases hyR : y.1 ∈ N.reg₂.V
      · rw [htoFun_reg y hyR, hK'E_inl_inl]
        by_cases hHyb : N.reg₂.IsHybrid y.1
        · obtain ⟨u, huW, _, huniq⟩ := hPar ⟨y.1, hyR⟩ hHyb
          exact iff_of_false
            (fun hxy ↦ (hRegV x.2).mp hxR (huniq x.1 hxy ▸ huW))
            (fun ⟨_, hnoH⟩ ↦ hnoH ((hHybφ ⟨y.1, hyR⟩).mp hHyb))
        · have hIff := hN.reg₂_isHybrid_iff_exists_parent_notLca2Verts hP hSep hyR
          have hIn := hIff.2 (fun h ↦ hHyb (hIff.1.mpr h))
          rw [← mem_inNeighbors, ← hIn, mem_inNeighbors, hadj ⟨x.1, hxR⟩ ⟨y.1, hyR⟩, iff_self_and]
          exact fun _ hKH ↦ hHyb ((hHybφ ⟨y.1, hyR⟩).mpr hKH)
      · have hyW : y.1 ∈ N.notLca2Verts := (hRegV y.2).not_left.mp hyR
        rcases htoFun_not y hyW with ⟨c, hyc, htree, hcHyb, _⟩
        rw [hyc, hK'E_inl_inr, ← mem_inNeighbors,
          ← (hN.reg₂_inNeighbors_eq_of_mem_notLca2Verts hP hSep hyW htree.1).1, mem_inNeighbors,
          hadj ⟨x.1, hxR⟩ c, iff_self_and]
        exact fun _ ↦ (hHybφ c).mp hcHyb
    · have hxW : x.1 ∈ N.notLca2Verts := (hRegV x.2).not_left.mp hxR
      rcases htoFun_not x hxW with ⟨c, hxc, htree, hcHyb, huniq⟩
      rw [hxc]
      by_cases hyR : y.1 ∈ N.reg₂.V
      · rw [htoFun_reg y hyR, hK'E_inr_inl, huniq y.1]
        refine ⟨fun hyc ↦ ?_,
          fun ⟨hEq, _, _⟩ ↦ (congrArg Subtype.val (φ.injective (Subtype.ext hEq))).symm⟩
        have hc_eq : c = ⟨y.1, hyR⟩ := Subtype.ext hyc.symm
        exact ⟨congrArg (fun z : N.reg₂.V ↦ (φ z).1) hc_eq, (φ c).2, (hHybφ c).mp hcHyb⟩
      · have hyW : y.1 ∈ N.notLca2Verts := (hRegV y.2).not_left.mp hyR
        rcases htoFun_not y hyW with ⟨c₂, hyc₂, _⟩
        rw [hyc₂]
        exact iff_of_false
          (fun hxy ↦ hN.child_notMem_notLca2Verts_of_mem_notLca2Verts hP hSep hxW hxy hyW)
          (hK'E_inr_inr (φ c).1 (φ c₂).1)
  refine ⟨hLeaves, ψ, hadj_ψ, fun x hxL ↦ ?_⟩
  simp only [ψ, Equiv.ofBijective_apply]
  have hxR : x.1 ∈ N.reg₂.V := N.mem_reg₂_V_iff.mpr (N.leaves_subset_lca2Verts hxL)
  rw [htoFun_reg x hxR, hfix ⟨x.1, hxR⟩ (N.reg₂_leaves.symm ▸ hxL)]

/-- For every separated phylogenetic normal DAG $N$, applying `reinsertSeparatedHybrids` to
`sumCanonicalDAG N.lcaRel` reconstructs $N$ up to leaf-map isomorphism with
$|V| \le 2|\mathcal{P}_2(\mathrm{leaves}(N))| \le 2|\mathrm{leaves}(N)|^2$ and
$|E| \le |\mathrm{leaves}(N)|^4 + |\mathcal{P}_2(\mathrm{leaves}(N))|$. -/
theorem IsNormal.leafMapIso_reinsertSeparatedHybrids_sumCanonicalDAG {N : DAG V}
    (hN : N.IsNormal) (hP : N.IsPhylogenetic) (hSep : N.IsSeparated) :
    N.LeafMapIso
      (reinsertSeparatedHybrids (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty))
      (fun x ↦ Sum.inl (Sum.inl x)) ∧
    (reinsertSeparatedHybrids (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty)).V.card ≤
      2 * (pairs2 N.leaves).card ∧
    (pairs2 N.leaves).card ≤ N.leaves.card ^ 2 ∧
    (reinsertSeparatedHybrids (sumCanonicalDAG N.lcaRel N.relQuotient_lcaRel_nonempty)).E.card ≤
      N.leaves.card ^ 4 + (pairs2 N.leaves).card := by
  have hK := N.sumCanonicalDAG_lcaRel_card_bounds
  exact ⟨hN.leafMapIso_reinsertSeparatedHybrids hP hSep N.reg₂_leafMapIso_sumCanonicalDAG_lcaRel,
    (card_reinsertSeparatedHybrids_V_le _).trans (Nat.mul_le_mul_left 2 hK.1), hK.2.1,
    (card_reinsertSeparatedHybrids_E_le _).trans (Nat.add_le_add hK.2.2 hK.1)⟩

end DAG

/-- The class of separated phylogenetic normal networks is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_separated_phylogenetic_normal :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧ N.IsNormal} :=
  isEncodedByRel_of_reg₂_iso_imp_iso fun _ ⟨_, hSepG, hPG, hNG⟩ _ ⟨_, hSepH, hPH, hNH⟩ hreg ↦
    DAG.iso_of_reg₂_iso_of_isSeparated_of_isPhylogenetic_of_isNormal
      hNG hPG hSepG hNH hPH hSepH hreg

/-! ### 5. Level-1 and Binary Network Encodings -/

/-- The class of binary normal networks is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_binary_normal :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsBinary ∧ N.IsNormal} := by
  refine isEncodedByRel_separated_phylogenetic_normal.mono ?_
  rintro N ⟨hNet, hBin, hN⟩
  exact ⟨hNet, hBin.isSeparated, hBin.isPhylogenetic, hN⟩

/-- The class of separated, phylogenetic, shortcut-free level-1 networks is encoded by
$\trianglelefteq$. -/
theorem isEncodedByRel_separated_phylogenetic_shortcutFree_levelOne [DecidableEq V] :
    IsEncodedByRel
      {N : DAG V | N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧
        N.IsShortcutFree ∧ N.IsLevelOne} := by
  refine isEncodedByRel_separated_phylogenetic_normal.mono ?_
  rintro N ⟨hNet, hSep, hP, hSF, hL1⟩
  exact ⟨hNet, hSep, hP, DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne hP hSF hL1⟩

/-- The class of shortcut-free binary level-1 networks is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_shortcutFree_binary_levelOne [DecidableEq V] :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsShortcutFree ∧ N.IsBinary ∧ N.IsLevelOne} := by
  refine isEncodedByRel_separated_phylogenetic_shortcutFree_levelOne.mono ?_
  rintro N ⟨hNet, hSF, hBin, hL1⟩
  exact ⟨hNet, hBin.isSeparated, hBin.isPhylogenetic, hSF, hL1⟩

/-- Combined encoding theorem for binary normal networks, separated phylogenetic shortcut-free
level-1 networks, and shortcut-free binary level-1 networks. -/
theorem cor_normal_rel [DecidableEq V] :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsBinary ∧ N.IsNormal} ∧
    IsEncodedByRel
      {N : DAG V | N.IsNetwork ∧ N.IsSeparated ∧ N.IsPhylogenetic ∧
        N.IsShortcutFree ∧ N.IsLevelOne} ∧
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsShortcutFree ∧ N.IsBinary ∧ N.IsLevelOne} :=
  ⟨isEncodedByRel_binary_normal,
   isEncodedByRel_separated_phylogenetic_shortcutFree_levelOne,
   isEncodedByRel_shortcutFree_binary_levelOne⟩

end Papers.arxiv_2606_16963
