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

public import Papers.arxiv_2606_16963.CanonicalDAGDef

/-!
# The Canonical DAG and 2-Regularization

This module formalizes the canonical DAG and 2-regularization theory from Marc Hellmuth, Anna
Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor
Constraints* (`arXiv:2606.16963v1`):

1. **Characterizations of 2-lca-relevance and 2-regularization**:
   `DAG.isTwoLCARelevant_iff_notLca2Verts_eq_empty`,
   `DAG.isTwoLCARelevant_iff_shortcutFree_eq_reg₂`, and
   `DAG.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂`.
2. **Structural properties of $\mathrm{Reg}_2(G)$**:
   `DAG.reg₂_isOn`, `DAG.reg₂_isPhylogenetic`, `DAG.reg₂_isTwoLCARelevant`,
   `DAG.reg₂_isRegular`, `DAG.IsRegular.isStrongPhylogenetic`, and size bounds `DAG.reg₂_card_V_le`.
3. **Isomorphism preservation and canonical DAG isomorphism**:
   general `DAG.GraphIso` and `DAG.Iso` property transfer, leaf-preserving maps `DAG.LeafMapIso`,
   same-type isomorphism `DAG.reg₂_iso_canonicalDAG_lcaRel` (`[Infinite V]`), and type-erased
   polynomial-size canonical DAG reconstruction `DAG.reg₂_leafMapIso_sumCanonicalDAG_lcaRel` and
   `DAG.sumCanonicalDAG_lcaRel_card_bounds` without `[Infinite V]`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{sec:CanonG}`,
  `\label{thm:cluster-iso-of-canG_NEW}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

variable {V : Type*}

namespace DAG

/-! ### 1. 2-Regularization and 2-LCA-Relevance -/

/-- The set $\overline{\mathfrak{lca}}_2(G)$ of non-2-lca-relevant vertices is disjoint from
$\mathrm{leaves}(G)$. -/
theorem notLca2Verts_disjoint_leaves (G : DAG V) : Disjoint G.notLca2Verts G.leaves := by
  classical
  rw [disjoint_left]
  intro v hv hleaf
  exact (mem_notLca2Verts.mp hv).2 (G.leaves_subset_lca2Verts hleaf)

private lemma notMem_notLca2Verts_of_mem_leaves (G : DAG V) :
    ∀ x ∈ G.leaves, x ∉ G.notLca2Verts := by
  intro x hx hxN
  exact (mem_notLca2Verts.mp hxN).2 (G.leaves_subset_lca2Verts hx)

private lemma exists_mem_V_notMem_notLca2Verts (G : DAG V) :
    ∃ x ∈ G.V, x ∉ G.notLca2Verts :=
  G.exists_mem_V_notMem_of_disjoint_leaves G.notMem_notLca2Verts_of_mem_leaves

/-- The vertex set of $\mathrm{Reg}_2(G)$ is $\mathfrak{lca}_2(G)$. -/
@[simp]
theorem reg₂_V (G : DAG V) : G.reg₂.V = G.lca2Verts := by
  classical
  change (G.ominus G.notLca2Verts).V = G.lca2Verts
  rw [ominus_V_of_nonempty G.exists_mem_V_notMem_notLca2Verts]
  ext v
  simp only [mem_sdiff, mem_notLca2Verts]
  exact ⟨fun ⟨hv, hnot⟩ ↦ by_contra fun h ↦ hnot ⟨hv, h⟩,
    fun hv ↦ ⟨G.lca2Verts_subset_V hv, fun ⟨_, hnot⟩ ↦ hnot hv⟩⟩

/-- The 2-regularization $\mathrm{Reg}_2(G)$ preserves the leaf set of $G$. -/
@[simp]
theorem reg₂_leaves (G : DAG V) : G.reg₂.leaves = G.leaves := by
  rw [reg₂_def, shortcutFree_leaves, ominus_leaves G.notMem_notLca2Verts_of_mem_leaves]

/-- If $G$ is a DAG on $X$, then $\mathrm{Reg}_2(G)$ is a DAG on $X$. -/
theorem reg₂_isOn {G : DAG V} {X : Finset V} (hG : G.IsOn X) : G.reg₂.IsOn X := by
  rwa [isOn_def, reg₂_leaves]

/-- The 2-regularization $\mathrm{Reg}_2(G)$ is shortcut-free. -/
theorem reg₂_isShortcutFree (G : DAG V) : G.reg₂.IsShortcutFree :=
  (G.ominus G.notLca2Verts).shortcutFree_isShortcutFree

/-- A DAG $G$ is 2-lca-relevant if and only if $\overline{\mathfrak{lca}}_2(G) = \emptyset$. -/
theorem isTwoLCARelevant_iff_notLca2Verts_eq_empty (G : DAG V) :
    G.IsTwoLCARelevant ↔ G.notLca2Verts = ∅ := by
  rw [isTwoLCARelevant_def, eq_empty_iff_forall_notMem]
  constructor
  · intro h v hv
    rcases mem_notLca2Verts.mp hv with ⟨hvV, hnot⟩
    exact hnot (mem_lca2Verts.mpr (h v hvV))
  · intro h v hvV
    by_contra hnot
    exact h v (mem_notLca2Verts.mpr ⟨hvV, fun hv ↦ hnot (mem_lca2Verts.mp hv)⟩)

/-- A DAG $G$ is 2-lca-relevant if and only if $G^- = \mathrm{Reg}_2(G)$. -/
theorem isTwoLCARelevant_iff_shortcutFree_eq_reg₂ (G : DAG V) :
    G.IsTwoLCARelevant ↔ G.shortcutFree = G.reg₂ := by
  constructor
  · intro h
    rw [isTwoLCARelevant_iff_notLca2Verts_eq_empty] at h
    rw [reg₂_def, h, ominus_empty]
  · intro h
    have hV : G.V = G.lca2Verts := by
      calc
        G.V = G.shortcutFree.V := rfl
        _ = G.reg₂.V := by rw [h]
        _ = G.lca2Verts := G.reg₂_V
    intro v hv
    exact mem_lca2Verts.mp (hV ▸ hv)

/-- A DAG $G$ is 2-lca-relevant and shortcut-free if and only if $G = \mathrm{Reg}_2(G)$. -/
theorem isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂ (G : DAG V) :
    G.IsTwoLCARelevant ∧ G.IsShortcutFree ↔ G = G.reg₂ := by
  constructor
  · rintro ⟨h2, hsf⟩
    exact (G.shortcutFree_eq_self_iff.mpr hsf).symm.trans
      (G.isTwoLCARelevant_iff_shortcutFree_eq_reg₂.mp h2)
  · intro h
    have hsf : G.IsShortcutFree := h.symm ▸ G.reg₂_isShortcutFree
    have hsf_eq : G.shortcutFree = G.reg₂ := (G.shortcutFree_eq_self_iff.mpr hsf).trans h
    exact ⟨G.isTwoLCARelevant_iff_shortcutFree_eq_reg₂.mpr hsf_eq, hsf⟩

/-! ### 2. Structural Properties of $\mathrm{Reg}_2(G)$ -/

/-- For all $u, v \in \mathfrak{lca}_2(G)$, $u \preceq_{\mathrm{Reg}_2(G)} v \iff u \preceq_G v$. -/
theorem reg₂_anc_iff {G : DAG V} {u v : V} (hu : u ∈ G.lca2Verts) (hv : v ∈ G.lca2Verts) :
    G.reg₂.Anc u v ↔ G.Anc u v := by
  rw [reg₂_def, anc_shortcutFree_iff]
  have huV : u ∈ G.V := G.lca2Verts_subset_V hu
  have hvV : v ∈ G.V := G.lca2Verts_subset_V hv
  have huN : u ∉ G.notLca2Verts := fun h ↦ (mem_notLca2Verts.mp h).2 hu
  have hvN : v ∉ G.notLca2Verts := fun h ↦ (mem_notLca2Verts.mp h).2 hv
  exact (G.ominus_anc_iff G.exists_mem_V_notMem_notLca2Verts huV huN hvV hvN).symm

/-- For every $u \in \mathfrak{lca}_2(G)$,
$\mathtt{C}_{\mathrm{Reg}_2(G)}(u) = \mathtt{C}_G(u)$. -/
theorem reg₂_cluster {G : DAG V} {u : V} (hu : u ∈ G.lca2Verts) :
    G.reg₂.cluster u = G.cluster u := by
  rw [reg₂_def, shortcutFree_cluster]
  have huV : u ∈ G.V := G.lca2Verts_subset_V hu
  have huN : u ∉ G.notLca2Verts := fun h ↦ (mem_notLca2Verts.mp h).2 hu
  exact G.ominus_cluster G.notMem_notLca2Verts_of_mem_leaves huV huN

/-- The cluster system of $\mathrm{Reg}_2(G)$ is $\mathfrak{C}^{\mathfrak{lca}_2}(G)$. -/
@[simp]
theorem reg₂_clusters (G : DAG V) : G.reg₂.clusters = G.lca2Clusters := by
  ext C
  rw [mem_clusters, mem_lca2Clusters]
  simp only [reg₂_V]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [G.reg₂_cluster hu]

/-- Unique pairwise LCAs of leaves in $G$ remain unique pairwise LCAs in $\mathrm{Reg}_2(G)$. -/
theorem reg₂_isUniqueLCA_of_isUniqueLCA {G : DAG V} {x y u : V}
    (hx : x ∈ G.leaves) (hy : y ∈ G.leaves) (hu : G.IsUniqueLCA x y u) :
    G.reg₂.IsUniqueLCA x y u := by
  have hu2 : u ∈ G.lca2Verts := mem_lca2Verts.mpr ⟨x, hx, y, hy, hu⟩
  have hx2 : x ∈ G.lca2Verts := G.leaves_subset_lca2Verts hx
  have hy2 : y ∈ G.lca2Verts := G.leaves_subset_lca2Verts hy
  rw [isUniqueLCA_iff_least] at hu ⊢
  refine ⟨⟨(G.reg₂_anc_iff hx2 hu2).mpr hu.1.1, (G.reg₂_anc_iff hy2 hu2).mpr hu.1.2⟩, ?_⟩
  intro w hw
  have hw2 : w ∈ G.lca2Verts := G.reg₂_V ▸ hw.1.2.1
  have hwG : G.IsCommonAnc x y w :=
    ⟨(G.reg₂_anc_iff hx2 hw2).mp hw.1, (G.reg₂_anc_iff hy2 hw2).mp hw.2⟩
  exact (G.reg₂_anc_iff hu2 hw2).mpr (hu.2 w hwG)

/-- For every DAG $G$, $\mathrm{Reg}_2(G)$ is 2-lca-relevant. -/
theorem reg₂_isTwoLCARelevant (G : DAG V) : G.reg₂.IsTwoLCARelevant := by
  intro u hu
  rw [reg₂_V, mem_lca2Verts] at hu
  rcases hu with ⟨x, hx, y, hy, hu⟩
  rw [reg₂_leaves]
  exact ⟨x, hx, y, hy, G.reg₂_isUniqueLCA_of_isUniqueLCA hx hy hu⟩

/-- In a 2-lca-relevant DAG $G$, $u \preceq_G v \iff \mathtt{C}_G(u) \subseteq \mathtt{C}_G(v)$
for all $u, v \in V(G)$. -/
theorem anc_iff_cluster_subset_of_isTwoLCARelevant {G : DAG V} (h2 : G.IsTwoLCARelevant)
    {u v : V} (hu : u ∈ G.V) (_hv : v ∈ G.V) :
    G.Anc u v ↔ G.cluster u ⊆ G.cluster v := by
  refine ⟨G.cluster_mono, fun hsub ↦ ?_⟩
  rcases h2 u hu with ⟨a, ha, b, hb, hab⟩
  rw [isUniqueLCA_iff_least] at hab
  have ha_in : a ∈ G.cluster v := hsub (mem_cluster.mpr ⟨ha, hab.1.1⟩)
  have hb_in : b ∈ G.cluster v := hsub (mem_cluster.mpr ⟨hb, hab.1.2⟩)
  exact hab.2 v ⟨(mem_cluster.mp ha_in).2, (mem_cluster.mp hb_in).2⟩

/-- In a 2-lca-relevant DAG $G$, distinct vertices have distinct clusters. -/
theorem cluster_eq_of_isTwoLCARelevant {G : DAG V} (h2 : G.IsTwoLCARelevant)
    {u v : V} (hu : u ∈ G.V) (hv : v ∈ G.V) (hC : G.cluster u = G.cluster v) :
    u = v := by
  have huv : G.Anc u v :=
    (G.anc_iff_cluster_subset_of_isTwoLCARelevant h2 hu hv).mpr hC.subset
  have hvu : G.Anc v u :=
    (G.anc_iff_cluster_subset_of_isTwoLCARelevant h2 hv hu).mpr hC.symm.subset
  exact G.anc_antisymm huv hvu

/-- Every shortcut-free and 2-lca-relevant DAG is regular. -/
theorem isRegular_of_isShortcutFree_of_isTwoLCARelevant {G : DAG V}
    (hsf : G.IsShortcutFree) (h2 : G.IsTwoLCARelevant) : G.IsRegular := by
  refine ⟨fun u hu v hv ↦ G.cluster_eq_of_isTwoLCARelevant h2 hu hv, fun u hu v hv ↦ ?_⟩
  rw [mem_subsetHasseArcs]
  have hCu : G.cluster u ∈ G.clusters := mem_clusters.mpr ⟨u, hu, rfl⟩
  have hCv : G.cluster v ∈ G.clusters := mem_clusters.mpr ⟨v, hv, rfl⟩
  constructor
  · intro he
    have hvu : G.StrictAnc v u := G.strictAnc_of_mem_E he
    have hssub : G.cluster v ⊂ G.cluster u := by
      rw [ssubset_iff_subset_ne]
      refine ⟨G.cluster_mono hvu.1, fun heq ↦ ?_⟩
      exact hvu.2 (G.cluster_eq_of_isTwoLCARelevant h2 hv hu heq)
    refine ⟨hCu, hCv, hssub, fun D hDC hvD hDu ↦ ?_⟩
    rcases mem_clusters.mp hDC with ⟨w, hwV, rfl⟩
    have hvw : G.Anc v w := (G.anc_iff_cluster_subset_of_isTwoLCARelevant h2 hv hwV).mpr hvD
    have hwu : G.Anc w u := (G.anc_iff_cluster_subset_of_isTwoLCARelevant h2 hwV hu).mpr hDu
    by_cases hwu_eq : w = u
    · exact Or.inl (congrArg G.cluster hwu_eq)
    · by_cases hwv_eq : w = v
      · exact Or.inr (congrArg G.cluster hwv_eq)
      · exact (hsf u v ⟨he, w, hwV, ⟨hvw, Ne.symm hwv_eq⟩, ⟨hwu, hwu_eq⟩⟩).elim
  · rintro ⟨_, _, hssub, hmin⟩
    have hvu : G.Anc v u :=
      (G.anc_iff_cluster_subset_of_isTwoLCARelevant h2 hv hu).mpr hssub.subset
    have hne : v ≠ u := fun h ↦ hssub.ne (congrArg G.cluster h)
    have hstr : G.StrictAnc v u := ⟨hvu, hne⟩
    rcases (strictAnc_iff_transGen.mp hstr) with ⟨_, _, htr⟩
    rcases TransGen.head'_iff.mp htr with ⟨w, huw, hwv⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv'
    · exact huw
    · have hwV : w ∈ G.V := G.snd_mem_V huw
      have hvw_str : G.StrictAnc v w := strictAnc_iff_transGen.mpr ⟨hv, hwV, hwv'⟩
      have hwu_str : G.StrictAnc w u := G.strictAnc_of_mem_E huw
      have hCw : G.cluster w ∈ G.clusters := mem_clusters.mpr ⟨w, hwV, rfl⟩
      rcases hmin (G.cluster w) hCw (G.cluster_mono hvw_str.1) (G.cluster_mono hwu_str.1) with
        heq | heq
      · exact (hwu_str.2 (G.cluster_eq_of_isTwoLCARelevant h2 hwV hu heq)).elim
      · exact (hvw_str.2 (G.cluster_eq_of_isTwoLCARelevant h2 hv hwV heq.symm)).elim

/-- Every regular DAG is strong-phylogenetic (contains no vertex of out-degree 1). -/
theorem IsRegular.isStrongPhylogenetic {G : DAG V} (hreg : G.IsRegular) :
    G.IsStrongPhylogenetic := by
  intro u hu hout
  rw [outdeg_def, card_eq_one] at hout
  rcases hout with ⟨v, hv_eq⟩
  have huv : (u, v) ∈ G.E := mem_outNeighbors.mp (hv_eq ▸ mem_singleton_self v)
  have hvV : v ∈ G.V := G.snd_mem_V huv
  have hC : G.cluster u = G.cluster v := by
    refine Subset.antisymm (fun x hx ↦ ?_) (G.cluster_mono (G.anc_of_mem_E huv))
    rcases mem_cluster.mp hx with ⟨hxL, hxu⟩
    have hne : x ≠ u := by
      rintro rfl
      exact (isLeaf_iff.mp (mem_leaves.mp hxL)).2 v huv
    rcases (strictAnc_iff_transGen.mp ⟨hxu, hne⟩) with ⟨_, _, htr⟩
    rcases TransGen.head'_iff.mp htr with ⟨w, huw, hwx⟩
    have hw_in : w ∈ G.outNeighbors u := mem_outNeighbors.mpr huw
    rw [hv_eq, mem_singleton] at hw_in
    subst hw_in
    exact mem_cluster.mpr ⟨hxL, G.leaves_subset_V hxL, hvV, hwx⟩
  exact (G.strictAnc_of_mem_E huv).2 (hreg.1 v hvV u hu hC.symm)

/-- Every regular DAG is phylogenetic. -/
theorem isPhylogenetic_of_isRegular {G : DAG V} (hreg : G.IsRegular) : G.IsPhylogenetic :=
  hreg.isStrongPhylogenetic.isPhylogenetic

/-- For every DAG $G$, $\mathrm{Reg}_2(G)$ is regular. -/
theorem reg₂_isRegular (G : DAG V) : G.reg₂.IsRegular :=
  G.reg₂.isRegular_of_isShortcutFree_of_isTwoLCARelevant
    G.reg₂_isShortcutFree G.reg₂_isTwoLCARelevant

/-- For every DAG $G$, $\mathrm{Reg}_2(G)$ is phylogenetic. -/
theorem reg₂_isPhylogenetic (G : DAG V) : G.reg₂.IsPhylogenetic :=
  G.reg₂.isPhylogenetic_of_isRegular G.reg₂_isRegular

/-! ### 3. Isomorphism Inheritance and Canonical DAG $\mathscr{G}_{\trianglelefteq_G}$ -/

private lemma card_filter_eq_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (P : V → Prop) (Q : W → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ v : G.V, P v.1 ↔ Q (φ v).1) :
    (G.V.filter P).card = (H.V.filter Q).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨(φ ⟨x.1, (mem_filter.mp x.2).1⟩).1,
        mem_filter.mpr ⟨(φ _).2, (hPQ _).mp (mem_filter.mp x.2).2⟩⟩
      invFun := fun y ↦ ⟨(φ.symm ⟨y.1, (mem_filter.mp y.2).1⟩).1,
        mem_filter.mpr ⟨(φ.symm _).2, (hPQ _).mpr (by simpa using (mem_filter.mp y.2).2)⟩⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }

/-- A graph isomorphism $\varphi : V(G) \simeq V(H)$ preserves out-degrees. -/
theorem outdeg_eq_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) (u : G.V) :
    G.outdeg u.1 = H.outdeg (φ u).1 := by
  classical
  exact card_filter_eq_of_equiv φ (fun v ↦ (u.1, v) ∈ G.E) (fun w ↦ ((φ u).1, w) ∈ H.E) (hadj u)

/-- A graph isomorphism $\varphi : V(G) \simeq V(H)$ preserves in-degrees. -/
theorem indeg_eq_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) (u : G.V) :
    G.indeg u.1 = H.indeg (φ u).1 := by
  classical
  exact card_filter_eq_of_equiv φ (fun v ↦ (v, u.1) ∈ G.E) (fun w ↦ (w, (φ u).1) ∈ H.E)
    (fun v ↦ hadj v u)

/-- A leaf-fixing isomorphism preserves the leaf set property `IsOn X`. -/
theorem Iso.isOn_iff {G H : DAG V} (h : G.Iso H) {X : Finset V} :
    G.IsOn X ↔ H.IsOn X := by
  rw [isOn_def, isOn_def, h.1]

/-- A leaf-fixing isomorphism preserves vertex clusters along the underlying bijection. -/
theorem cluster_eq_of_iso_equiv {G H : DAG V} (hleaves : G.leaves = H.leaves)
    (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E)
    (hfix : ∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = x.1) (u : G.V) :
    H.cluster (φ u).1 = G.cluster u.1 := by
  ext x
  rw [mem_cluster, mem_cluster, ← hleaves]
  refine and_congr_right fun hxL ↦ ?_
  have hxV : x ∈ G.V := G.leaves_subset_V hxL
  have hanc := (anc_iff_of_equiv φ hadj ⟨x, hxV⟩ u).symm
  rwa [hfix ⟨x, hxV⟩ hxL] at hanc

/-- Isomorphic DAGs have identical cluster systems: $G \simeq H \implies
\mathfrak{C}(G) = \mathfrak{C}(H)$. -/
theorem Iso.clusters_eq {G H : DAG V} (h : G.Iso H) : G.clusters = H.clusters := by
  rcases h with ⟨hleaves, φ, hadj, hfix⟩
  ext C
  rw [mem_clusters, mem_clusters]
  refine ⟨fun ⟨u, huV, hCu⟩ ↦ ⟨(φ ⟨u, huV⟩).1, (φ ⟨u, huV⟩).2,
    (cluster_eq_of_iso_equiv hleaves φ hadj hfix ⟨u, huV⟩).trans hCu⟩, fun ⟨w, hwV, hCw⟩ ↦ ?_⟩
  let u := φ.symm ⟨w, hwV⟩
  have h1 := cluster_eq_of_iso_equiv hleaves φ hadj hfix u
  rw [Equiv.apply_symm_apply] at h1
  exact ⟨u.1, u.2, h1.symm.trans hCw⟩

/-- Leaf-fixing isomorphism preserves `IsPhylogenetic`. -/
theorem Iso.isPhylogenetic_iff {G H : DAG V} (h : G.Iso H) :
    G.IsPhylogenetic ↔ H.IsPhylogenetic := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsPhylogenetic → B.IsPhylogenetic := by
    intro A B ⟨_, φ, hadj, _⟩ hP w hwV
    let u := φ.symm ⟨w, hwV⟩
    have hφu : φ u = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
    have hout := outdeg_eq_of_equiv φ hadj u
    have hin := indeg_eq_of_equiv φ hadj u
    rw [hφu] at hout hin
    rw [← hout, ← hin]
    exact hP u.1 u.2
  exact ⟨imp h, imp h.symm⟩

/-- Leaf-fixing isomorphism preserves `IsStrongPhylogenetic`. -/
theorem Iso.isStrongPhylogenetic_iff {G H : DAG V} (h : G.Iso H) :
    G.IsStrongPhylogenetic ↔ H.IsStrongPhylogenetic := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsStrongPhylogenetic → B.IsStrongPhylogenetic := by
    intro A B ⟨_, φ, hadj, _⟩ hP w hwV
    let u := φ.symm ⟨w, hwV⟩
    have hout := outdeg_eq_of_equiv φ hadj u
    rw [Equiv.apply_symm_apply] at hout
    rw [← hout]
    exact hP u.1 u.2
  exact ⟨imp h, imp h.symm⟩

/-- Leaf-fixing isomorphism preserves `IsTwoLCARelevant`. -/
theorem Iso.isTwoLCARelevant_iff {G H : DAG V} (h : G.Iso H) :
    G.IsTwoLCARelevant ↔ H.IsTwoLCARelevant := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsTwoLCARelevant → B.IsTwoLCARelevant := by
    intro A B ⟨hleaves, φ, hadj, hfix⟩ h2 w hwV
    let u := φ.symm ⟨w, hwV⟩
    rcases h2 u.1 u.2 with ⟨x, hxL, y, hyL, hLCA⟩
    have hp : pairSet x y ⊆ A.leaves := subset_of_mem_pairs2 (pairSet_mem_pairs2 hxL hyL)
    rw [← isSetUniqueLCA_pairSet_iff] at hLCA
    have hLCAB := (isSetUniqueLCA_iff_of_equiv φ hadj hfix hp u).mp hLCA
    rw [Equiv.apply_symm_apply, isSetUniqueLCA_pairSet_iff] at hLCAB
    exact ⟨x, hleaves ▸ hxL, y, hleaves ▸ hyL, hLCAB⟩
  exact ⟨imp h, imp h.symm⟩

/-- Leaf-fixing isomorphism preserves `IsRegular`. -/
theorem Iso.isRegular_iff {G H : DAG V} (h : G.Iso H) :
    G.IsRegular ↔ H.IsRegular := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsRegular → B.IsRegular := by
    intro A B hAB hreg
    have hC := hAB.clusters_eq
    rcases hAB with ⟨hleaves, φ, hadj, hfix⟩
    refine ⟨fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · let u₁ := φ.symm ⟨w₁, hw₁⟩
      let u₂ := φ.symm ⟨w₂, hw₂⟩
      have hC₁ := cluster_eq_of_iso_equiv hleaves φ hadj hfix u₁
      have hC₂ := cluster_eq_of_iso_equiv hleaves φ hadj hfix u₂
      rw [Equiv.apply_symm_apply] at hC₁ hC₂
      have hu_eq : u₁ = u₂ :=
        Subtype.ext (hreg.1 u₁.1 u₁.2 u₂.1 u₂.2 (hC₁.symm.trans (heq.trans hC₂)))
      exact congrArg Subtype.val ((Equiv.apply_symm_apply φ ⟨w₁, hw₁⟩).symm.trans
        ((congrArg φ hu_eq).trans (Equiv.apply_symm_apply φ ⟨w₂, hw₂⟩)))
    · let u₁ := φ.symm ⟨w₁, hw₁⟩
      let u₂ := φ.symm ⟨w₂, hw₂⟩
      have hC₁ := cluster_eq_of_iso_equiv hleaves φ hadj hfix u₁
      have hC₂ := cluster_eq_of_iso_equiv hleaves φ hadj hfix u₂
      have hedge := hadj u₁ u₂
      rw [Equiv.apply_symm_apply] at hC₁ hC₂ hedge
      rw [Equiv.apply_symm_apply] at hedge
      rw [← hedge, hreg.2 u₁.1 u₁.2 u₂.1 u₂.2, hC₁, hC₂, hC]
  exact ⟨imp h, imp h.symm⟩

/-- Leaf-fixing isomorphism preserves `IsNetwork`. -/
theorem Iso.isNetwork_iff {G H : DAG V} (h : G.Iso H) :
    G.IsNetwork ↔ H.IsNetwork := by
  rcases h with ⟨_, φ, hadj, _⟩
  have hcard : G.roots.card = H.roots.card := by
    classical
    exact card_filter_eq_of_equiv φ (fun v ↦ G.indeg v = 0) (fun w ↦ H.indeg w = 0)
      (fun v ↦ by rw [indeg_eq_of_equiv φ hadj v])
  rw [isNetwork_def, isNetwork_def, hcard]

/-- Leaf-fixing isomorphism preserves `IsTree`. -/
theorem Iso.isTree_iff {G H : DAG V} (h : G.Iso H) :
    G.IsTree ↔ H.IsTree := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsTree → B.IsTree := by
    intro A B hAB ⟨hnet, hnh⟩
    refine ⟨hAB.isNetwork_iff.mp hnet, ?_⟩
    rcases hAB with ⟨_, φ, hadj, _⟩
    intro w hwV ⟨_, hin⟩
    let u := φ.symm ⟨w, hwV⟩
    have huin : 2 ≤ A.indeg u.1 := by
      rw [indeg_eq_of_equiv φ hadj u, Equiv.apply_symm_apply]
      exact hin
    exact hnh u.1 u.2 ⟨u.2, huin⟩
  exact ⟨imp h, imp h.symm⟩

/-- Leaf-fixing isomorphism preserves `IsShortcutFree`. -/
theorem Iso.isShortcutFree_iff {G H : DAG V} (h : G.Iso H) :
    G.IsShortcutFree ↔ H.IsShortcutFree := by
  have imp : ∀ {A B : DAG V}, A.Iso B → A.IsShortcutFree → B.IsShortcutFree := by
    intro A B ⟨_, φ, hadj, _⟩ hSF u w ⟨huw, z, hzV, hwz, hzu⟩
    let u₀ := φ.symm ⟨u, B.fst_mem_V huw⟩
    let w₀ := φ.symm ⟨w, B.snd_mem_V huw⟩
    let z₀ := φ.symm ⟨z, hzV⟩
    have hφu : φ u₀ = ⟨u, B.fst_mem_V huw⟩ := Equiv.apply_symm_apply φ _
    have hφw : φ w₀ = ⟨w, B.snd_mem_V huw⟩ := Equiv.apply_symm_apply φ _
    have hφz : φ z₀ = ⟨z, hzV⟩ := Equiv.apply_symm_apply φ _
    have huw₀ : (u₀.1, w₀.1) ∈ A.E := (hadj u₀ w₀).mpr (by rw [hφu, hφw]; exact huw)
    have hwz₀ : A.StrictAnc w₀.1 z₀.1 :=
      (strictAnc_iff_of_equiv φ hadj w₀ z₀).mpr (by rw [hφw, hφz]; exact hwz)
    have hzu₀ : A.StrictAnc z₀.1 u₀.1 :=
      (strictAnc_iff_of_equiv φ hadj z₀ u₀).mpr (by rw [hφz, hφu]; exact hzu)
    exact hSF u₀.1 w₀.1 ⟨huw₀, z₀.1, z₀.2, hwz₀, hzu₀⟩
  exact ⟨imp h, imp h.symm⟩

/-- Cross-type isomorphism preserving leaf labels under an explicit map `ι : V → W`, used to
relate a DAG on `V` to its polynomial-size canonical DAG in `V ⊕ Finset (Finset V)` without
assuming `[Infinite V]`. -/
def LeafMapIso {W : Type*} (G : DAG V) (H : DAG W) (ι : V → W) : Prop :=
  (∀ y : W, y ∈ H.leaves ↔ ∃ x ∈ G.leaves, ι x = y) ∧
    ∃ φ : G.V ≃ H.V,
      (∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) ∧
      (∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = ι x.1)

/-- Definitional unfolding of `DAG.LeafMapIso`. -/
lemma leafMapIso_def {W : Type*} (G : DAG V) (H : DAG W) (ι : V → W) :
    G.LeafMapIso H ι =
      ((∀ y : W, y ∈ H.leaves ↔ ∃ x ∈ G.leaves, ι x = y) ∧
        ∃ φ : G.V ≃ H.V,
          (∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) ∧
          (∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = ι x.1)) := rfl

theorem LeafMapIso.leaves_eq {W : Type*} [DecidableEq W] {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : H.leaves = G.leaves.image ι := by
  ext y
  rw [mem_image]
  exact h.1 y

theorem LeafMapIso.graphIso {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : G.GraphIso H :=
  ⟨h.2.choose, h.2.choose_spec.1⟩

theorem LeafMapIso.card_V_eq {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : H.V.card = G.V.card := by
  classical
  rcases h with ⟨_, φ, _, _⟩
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr φ.symm

theorem LeafMapIso.card_E_eq {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : H.E.card = G.E.card := by
  classical
  rcases h with ⟨_, φ, hadj, _⟩
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun (e : H.E) ↦
        ⟨((φ.symm ⟨e.1.1, H.fst_mem_V e.2⟩).1, (φ.symm ⟨e.1.2, H.snd_mem_V e.2⟩).1), by
          rw [hadj]
          simp⟩
      invFun := fun (e : G.E) ↦
        ⟨((φ ⟨e.1.1, G.fst_mem_V e.2⟩).1, (φ ⟨e.1.2, G.snd_mem_V e.2⟩).1),
          (hadj _ _).mp e.2⟩
      left_inv := fun (e : H.E) ↦ by ext <;> simp
      right_inv := fun (e : G.E) ↦ by ext <;> simp }

theorem LeafMapIso.isPhylogenetic_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : G.IsPhylogenetic ↔ H.IsPhylogenetic := by
  rcases h with ⟨_, φ, hadj, _⟩
  constructor
  · intro hP w hwV
    let u := φ.symm ⟨w, hwV⟩
    have hφu : φ u = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
    have hout := outdeg_eq_of_equiv φ hadj u
    have hin := indeg_eq_of_equiv φ hadj u
    rw [hφu] at hout hin
    rw [← hout, ← hin]
    exact hP u.1 u.2
  · intro hP u huV
    rw [outdeg_eq_of_equiv φ hadj ⟨u, huV⟩, indeg_eq_of_equiv φ hadj ⟨u, huV⟩]
    exact hP _ (φ ⟨u, huV⟩).2

theorem LeafMapIso.isStrongPhylogenetic_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : G.IsStrongPhylogenetic ↔ H.IsStrongPhylogenetic := by
  rcases h with ⟨_, φ, hadj, _⟩
  constructor
  · intro hP w hwV
    let u := φ.symm ⟨w, hwV⟩
    have hφu : φ u = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
    have hout := outdeg_eq_of_equiv φ hadj u
    rw [hφu] at hout
    rw [← hout]
    exact hP u.1 u.2
  · intro hP u huV
    rw [outdeg_eq_of_equiv φ hadj ⟨u, huV⟩]
    exact hP _ (φ ⟨u, huV⟩).2

theorem LeafMapIso.isShortcutFree_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) : G.IsShortcutFree ↔ H.IsShortcutFree := by
  rcases h with ⟨_, φ, hadj, _⟩
  constructor
  · intro hSF u w ⟨huw, z, hzV, hwz, hzu⟩
    let u₀ := φ.symm ⟨u, H.fst_mem_V huw⟩
    let w₀ := φ.symm ⟨w, H.snd_mem_V huw⟩
    let z₀ := φ.symm ⟨z, hzV⟩
    have hφu : φ u₀ = ⟨u, H.fst_mem_V huw⟩ := Equiv.apply_symm_apply φ _
    have hφw : φ w₀ = ⟨w, H.snd_mem_V huw⟩ := Equiv.apply_symm_apply φ _
    have hφz : φ z₀ = ⟨z, hzV⟩ := Equiv.apply_symm_apply φ _
    exact hSF u₀.1 w₀.1 ⟨(hadj u₀ w₀).mpr (by rw [hφu, hφw]; exact huw), z₀.1, z₀.2,
      (strictAnc_iff_of_equiv φ hadj w₀ z₀).mpr (by rw [hφw, hφz]; exact hwz),
      (strictAnc_iff_of_equiv φ hadj z₀ u₀).mpr (by rw [hφz, hφu]; exact hzu)⟩
  · intro hSF u w ⟨huw, z, hzV, hwz, hzu⟩
    exact hSF (φ ⟨u, G.fst_mem_V huw⟩).1 (φ ⟨w, G.snd_mem_V huw⟩).1
      ⟨(hadj ⟨u, G.fst_mem_V huw⟩ ⟨w, G.snd_mem_V huw⟩).mp huw,
        (φ ⟨z, hzV⟩).1, (φ ⟨z, hzV⟩).2,
        (strictAnc_iff_of_equiv φ hadj ⟨w, G.snd_mem_V huw⟩ ⟨z, hzV⟩).mp hwz,
        (strictAnc_iff_of_equiv φ hadj ⟨z, hzV⟩ ⟨u, G.fst_mem_V huw⟩).mp hzu⟩

theorem LeafMapIso.isTwoLCARelevant_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (h : G.LeafMapIso H ι) :
    G.IsTwoLCARelevant ↔ H.IsTwoLCARelevant := by
  classical
  have hleaves := h.leaves_eq
  rcases h with ⟨_, φ, hadj, hfix⟩
  have hL_eq : ∀ {x : V}, x ∈ G.leaves → ι x ∈ H.leaves := fun hx ↦ hleaves ▸ mem_image_of_mem ι hx
  have hL_rev : ∀ {y : W}, y ∈ H.leaves → ∃ x ∈ G.leaves, ι x = y := by
    intro y hy
    rw [hleaves] at hy
    exact mem_image.mp hy
  have hUCA : ∀ {x y : V} {u : G.V}, x ∈ G.leaves → y ∈ G.leaves →
      (G.IsUniqueLCA x y u.1 ↔ H.IsUniqueLCA (ι x) (ι y) (φ u).1) := by
    intro x y u hx hy
    have hCA : ∀ w : G.V, G.IsCommonAnc x y w.1 ↔ H.IsCommonAnc (ι x) (ι y) (φ w).1 := fun w ↦ by
      simp only [isCommonAnc_def]
      have hx_anc := anc_iff_of_equiv φ hadj ⟨x, G.leaves_subset_V hx⟩ w
      have hy_anc := anc_iff_of_equiv φ hadj ⟨y, G.leaves_subset_V hy⟩ w
      rw [hfix ⟨x, G.leaves_subset_V hx⟩ hx] at hx_anc
      rw [hfix ⟨y, G.leaves_subset_V hy⟩ hy] at hy_anc
      rw [hx_anc, hy_anc]
    rw [isUniqueLCA_iff_least, isUniqueLCA_iff_least, hCA u]
    refine and_congr_right fun _ ↦ ⟨fun hleast w hw ↦ ?_, fun hleast w hw ↦ ?_⟩
    · let w₀ := φ.symm ⟨w, hw.1.2.1⟩
      have hφw₀ : φ w₀ = ⟨w, hw.1.2.1⟩ := Equiv.apply_symm_apply φ _
      have hw₀ : G.IsCommonAnc x y w₀.1 := (hCA w₀).mpr (by rw [hφw₀]; exact hw)
      have hanc := (anc_iff_of_equiv φ hadj u w₀).mp (hleast w₀.1 hw₀)
      rwa [hφw₀] at hanc
    · exact (anc_iff_of_equiv φ hadj u ⟨w, hw.1.2.1⟩).mpr
        (hleast _ ((hCA ⟨w, hw.1.2.1⟩).mp hw))
  constructor
  · intro h2 w hwV
    let u := φ.symm ⟨w, hwV⟩
    have hφu : φ u = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
    rcases h2 u.1 u.2 with ⟨x, hx, y, hy, hxy⟩
    have hxyH := (hUCA hx hy).mp hxy
    rw [hφu] at hxyH
    exact ⟨ι x, hL_eq hx, ι y, hL_eq hy, hxyH⟩
  · intro h2 u huV
    rcases h2 (φ ⟨u, huV⟩).1 (φ ⟨u, huV⟩).2 with ⟨x', hx', y', hy', hxy'⟩
    rcases hL_rev hx' with ⟨x, hx, rfl⟩
    rcases hL_rev hy' with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, (hUCA hx hy).mpr hxy'⟩

theorem LeafMapIso.isRegular_iff {W : Type*} {G : DAG V} {H : DAG W} {ι : V → W}
    (hι : Function.Injective ι) (h : G.LeafMapIso H ι) :
    G.IsRegular ↔ H.IsRegular := by
  classical
  have hleaves := h.leaves_eq
  rcases h with ⟨_, φ, hadj, hfix⟩
  have hcluster_img : ∀ u : G.V, H.cluster (φ u).1 = (G.cluster u.1).image ι := by
    intro u
    ext y
    rw [mem_cluster, mem_image, hleaves]
    constructor
    · rintro ⟨hy, hyu⟩
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxV : x ∈ G.V := G.leaves_subset_V hx
      have hanc := (anc_iff_of_equiv φ hadj ⟨x, hxV⟩ u).mpr
        (by rwa [hfix ⟨x, hxV⟩ hx])
      exact ⟨x, mem_cluster.mpr ⟨hx, hanc⟩, rfl⟩
    · rintro ⟨x, hxC, rfl⟩
      rcases mem_cluster.mp hxC with ⟨hxL, hxu⟩
      have hxV : x ∈ G.V := G.leaves_subset_V hxL
      have hanc := (anc_iff_of_equiv φ hadj ⟨x, hxV⟩ u).mp hxu
      rw [hfix ⟨x, hxV⟩ hxL] at hanc
      exact ⟨mem_image_of_mem ι hxL, hanc⟩
  have hclusters_eq : H.clusters = G.clusters.image (fun C ↦ C.image ι) := by
    ext D
    rw [mem_clusters, mem_image]
    constructor
    · rintro ⟨w, hwV, rfl⟩
      let u := φ.symm ⟨w, hwV⟩
      have hφu : φ u = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ _
      refine ⟨G.cluster u.1, mem_clusters.mpr ⟨u.1, u.2, rfl⟩, ?_⟩
      rw [← hcluster_img u, hφu]
    · rintro ⟨C, hCG, rfl⟩
      rcases mem_clusters.mp hCG with ⟨u, huV, rfl⟩
      exact ⟨(φ ⟨u, huV⟩).1, (φ ⟨u, huV⟩).2, hcluster_img ⟨u, huV⟩⟩
  have himg_inj : ∀ {A B : Finset V}, A.image ι = B.image ι → A = B := fun {A B} hAB ↦ by
    ext x
    constructor <;> intro hx
    · have : ι x ∈ B.image ι := hAB ▸ mem_image_of_mem ι hx
      rcases mem_image.mp this with ⟨y, hy, hyx⟩
      exact hι hyx ▸ hy
    · have : ι x ∈ A.image ι := hAB.symm ▸ mem_image_of_mem ι hx
      rcases mem_image.mp this with ⟨y, hy, hyx⟩
      exact hι hyx ▸ hy
  have himg_ssub : ∀ {A B : Finset V}, A.image ι ⊂ B.image ι ↔ A ⊂ B := fun {A B} ↦ by
    rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne]
    refine and_congr ⟨fun hsub x hx ↦ ?_, fun hsub ↦ Finset.image_subset_image hsub⟩
      ⟨fun hne heq ↦ hne (congrArg (fun S ↦ S.image ι) heq), fun hne heq ↦ hne (himg_inj heq)⟩
    rcases mem_image.mp (hsub (mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
    exact hι hyx ▸ hy
  have hHasse_iff : ∀ u v : G.V,
      ((G.cluster u.1).image ι, (G.cluster v.1).image ι) ∈ subsetHasseArcs H.clusters ↔
        (G.cluster u.1, G.cluster v.1) ∈ subsetHasseArcs G.clusters := fun u v ↦ by
    rw [mem_subsetHasseArcs, mem_subsetHasseArcs, hclusters_eq]
    have hmem : ∀ w : G.V, (G.cluster w.1).image ι ∈ G.clusters.image (fun C ↦ C.image ι) :=
      fun w ↦ mem_image_of_mem _ (mem_clusters.mpr ⟨w.1, w.2, rfl⟩)
    rw [and_iff_right (hmem u), and_iff_right (hmem v),
      and_iff_right (mem_clusters.mpr ⟨u.1, u.2, rfl⟩),
      and_iff_right (mem_clusters.mpr ⟨v.1, v.2, rfl⟩), himg_ssub]
    refine and_congr_right fun _ ↦ ⟨fun hmin D hDG hvD hDu ↦ ?_, fun hmin D hDH hvD hDu ↦ ?_⟩
    · rcases hmin (D.image ι) (mem_image_of_mem _ hDG)
        (Finset.image_subset_image hvD) (Finset.image_subset_image hDu) with hEq | hEq
      · exact Or.inl (himg_inj hEq)
      · exact Or.inr (himg_inj hEq)
    · rcases mem_image.mp hDH with ⟨D₀, hD₀, rfl⟩
      have h1 : G.cluster v.1 ⊆ D₀ := by
        intro x hx
        rcases mem_image.mp (hvD (mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
        exact hι hyx ▸ hy
      have h2 : D₀ ⊆ G.cluster u.1 := by
        intro x hx
        rcases mem_image.mp (hDu (mem_image_of_mem ι hx)) with ⟨y, hy, hyx⟩
        exact hι hyx ▸ hy
      rcases hmin D₀ hD₀ h1 h2 with rfl | rfl <;> simp
  constructor
  · intro hG
    refine ⟨fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    · let u₁ := φ.symm ⟨w₁, hw₁⟩
      let u₂ := φ.symm ⟨w₂, hw₂⟩
      have h1 : φ u₁ = ⟨w₁, hw₁⟩ := Equiv.apply_symm_apply φ _
      have h2 : φ u₂ = ⟨w₂, hw₂⟩ := Equiv.apply_symm_apply φ _
      have hC : G.cluster u₁.1 = G.cluster u₂.1 := himg_inj (by
        rw [← hcluster_img u₁, ← hcluster_img u₂, h1, h2, heq])
      have hu : u₁ = u₂ := Subtype.ext (hG.1 u₁.1 u₁.2 u₂.1 u₂.2 hC)
      calc
        w₁ = (φ u₁).1 := congrArg Subtype.val h1.symm
        _ = (φ u₂).1 := by rw [hu]
        _ = w₂ := congrArg Subtype.val h2
    · let u₁ := φ.symm ⟨w₁, hw₁⟩
      let u₂ := φ.symm ⟨w₂, hw₂⟩
      have h1 : φ u₁ = ⟨w₁, hw₁⟩ := Equiv.apply_symm_apply φ _
      have h2 : φ u₂ = ⟨w₂, hw₂⟩ := Equiv.apply_symm_apply φ _
      have hedge : (w₁, w₂) ∈ H.E ↔ (u₁.1, u₂.1) ∈ G.E := by
        have := hadj u₁ u₂
        rw [h1, h2] at this
        exact this.symm
      rw [hedge, hG.2 u₁.1 u₁.2 u₂.1 u₂.2, ← hHasse_iff u₁ u₂,
        ← hcluster_img u₁, ← hcluster_img u₂, h1, h2]
  · intro hH
    refine ⟨fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · have hC : H.cluster (φ ⟨u₁, hu₁⟩).1 = H.cluster (φ ⟨u₂, hu₂⟩).1 := by
        rw [hcluster_img, hcluster_img, heq]
      have hφ_eq : φ ⟨u₁, hu₁⟩ = φ ⟨u₂, hu₂⟩ :=
        Subtype.ext (hH.1 _ (φ ⟨u₁, hu₁⟩).2 _ (φ ⟨u₂, hu₂⟩).2 hC)
      exact congrArg Subtype.val (φ.injective hφ_eq)
    · rw [hadj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩, hH.2 _ (φ ⟨u₁, hu₁⟩).2 _ (φ ⟨u₂, hu₂⟩).2,
        hcluster_img, hcluster_img, hHasse_iff ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]

/-- For a vertex $u$ of $G$, the equivalence class of pairs
$q \in \mathcal{P}_2(\mathrm{leaves}(G))$ having $u$ as their unique LCA in $G$. -/
noncomputable def lcaClass (G : DAG V) (u : V) : Finset (Finset V) := by
  classical exact (pairs2 G.leaves).filter (fun q ↦ G.IsSetUniqueLCA q u)

@[simp]
theorem mem_lcaClass {G : DAG V} {u : V} {q : Finset V} :
    q ∈ G.lcaClass u ↔ q ∈ pairs2 G.leaves ∧ G.IsSetUniqueLCA q u := by
  change q ∈ (by classical exact (pairs2 G.leaves).filter (fun q ↦ G.IsSetUniqueLCA q u)) ↔ _
  classical
  exact mem_filter

theorem relEquivClass_lcaRel_eq_lcaClass {G : DAG V} {p : Finset V} {u : V}
    (hp : p ∈ pairs2 G.leaves) (hu : G.IsSetUniqueLCA p u) :
    relEquivClass G.lcaRel p = G.lcaClass u := by
  ext q
  rw [mem_relEquivClass, mem_relSupport_lcaRel_iff, mem_lcaClass]
  constructor
  · rintro ⟨⟨hq, v, hv⟩, hpq, hqp⟩
    refine ⟨hq, ?_⟩
    rcases mem_lcaRel.mp hpq with ⟨_, _, u₁, v₁, hu₁, hv₁, huv⟩
    rcases mem_lcaRel.mp hqp with ⟨_, _, v₂, u₂, hv₂, hu₂, hvu⟩
    rw [G.isSetUniqueLCA_unique hu₁ hu, G.isSetUniqueLCA_unique hv₁ hv] at huv
    rw [G.isSetUniqueLCA_unique hv₂ hv, G.isSetUniqueLCA_unique hu₂ hu] at hvu
    rwa [G.anc_antisymm huv hvu]
  · rintro ⟨hq, hqu⟩
    have huV : u ∈ G.V := hu.1.1.1
    exact ⟨⟨hq, u, hqu⟩,
      mem_lcaRel.mpr ⟨hp, hq, u, u, hu, hqu, G.anc_refl huV⟩,
      mem_lcaRel.mpr ⟨hq, hp, u, u, hqu, hu, G.anc_refl huV⟩⟩

theorem lcaClass_nonempty_of_mem_lca2Verts {G : DAG V} {u : V} (hu : u ∈ G.lca2Verts) :
    (G.lcaClass u).Nonempty := by
  rcases mem_lca2Verts.mp hu with ⟨x, hx, y, hy, hLCA⟩
  exact ⟨pairSet x y, mem_lcaClass.mpr ⟨pairSet_mem_pairs2 hx hy,
    isSetUniqueLCA_pairSet_iff.mpr hLCA⟩⟩

theorem mem_relQuotient_lcaRel_iff {G : DAG V} {C : Finset (Finset V)} :
    C ∈ relQuotient G.lcaRel ↔ ∃ u ∈ G.lca2Verts, G.lcaClass u = C := by
  rw [mem_relQuotient]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases mem_relSupport_lcaRel_iff.mp hp with ⟨hp2, u, hu⟩
    rcases mem_pairs2.mp hp2 with ⟨x, hx, y, hy, rfl⟩
    exact ⟨u, mem_lca2Verts.mpr ⟨x, hx, y, hy, isSetUniqueLCA_pairSet_iff.mp hu⟩,
      (G.relEquivClass_lcaRel_eq_lcaClass hp2 hu).symm⟩
  · rintro ⟨u, hu2, rfl⟩
    rcases mem_lca2Verts.mp hu2 with ⟨x, hx, y, hy, hLCA⟩
    have hp2 : pairSet x y ∈ pairs2 G.leaves := pairSet_mem_pairs2 hx hy
    have hu : G.IsSetUniqueLCA (pairSet x y) u := isSetUniqueLCA_pairSet_iff.mpr hLCA
    exact ⟨pairSet x y, mem_relSupport_lcaRel_iff.mpr ⟨hp2, u, hu⟩,
      G.relEquivClass_lcaRel_eq_lcaClass hp2 hu⟩

theorem relQuotient_lcaRel_nonempty (G : DAG V) : (relQuotient G.lcaRel).Nonempty := by
  rcases G.lca2Verts_nonempty with ⟨u, hu⟩
  exact ⟨G.lcaClass u, mem_relQuotient_lcaRel_iff.mpr ⟨u, hu, rfl⟩⟩

theorem lcaClass_injOn_lca2Verts (G : DAG V) : Set.InjOn G.lcaClass G.lca2Verts := by
  intro u hu v _hv heq
  rcases G.lcaClass_nonempty_of_mem_lca2Verts hu with ⟨p, hp⟩
  exact G.isSetUniqueLCA_unique (mem_lcaClass.mp hp).2 (mem_lcaClass.mp (heq ▸ hp)).2

theorem lcaClass_leaf {G : DAG V} {x : V} (hx : x ∈ G.leaves) :
    G.lcaClass x = {pairSet x x} := by
  ext q
  rw [mem_lcaClass, mem_singleton]
  constructor
  · rintro ⟨hq2, hqx⟩
    rcases mem_pairs2.mp hq2 with ⟨a, _ha, b, _hb, rfl⟩
    rw [isSetUniqueLCA_pairSet_iff] at hqx
    rw [G.anc_leaf_eq hx hqx.1.1.1, G.anc_leaf_eq hx hqx.1.1.2]
  · rintro rfl
    exact ⟨pairSet_mem_pairs2 hx hx,
      isSetUniqueLCA_pairSet_iff.mpr (G.isUniqueLCA_self (G.leaves_subset_V hx))⟩

theorem relQuotientLe_lcaClass_iff {G : DAG V} {u v : V}
    (hu : u ∈ G.lca2Verts) (hv : v ∈ G.lca2Verts) :
    relQuotientLe G.lcaRel (G.lcaClass u) (G.lcaClass v) ↔ G.Anc u v := by
  rw [relQuotientLe_def]
  constructor
  · rintro ⟨_, _, hrel, _⟩
    rcases G.lcaClass_nonempty_of_mem_lca2Verts hu with ⟨p, hp⟩
    rcases G.lcaClass_nonempty_of_mem_lca2Verts hv with ⟨q, hq⟩
    rcases mem_lcaRel.mp (hrel p hp q hq) with ⟨_, _, u', v', hu', hv', huv'⟩
    rwa [← G.isSetUniqueLCA_unique hu' (mem_lcaClass.mp hp).2,
      ← G.isSetUniqueLCA_unique hv' (mem_lcaClass.mp hq).2]
  · intro huv
    refine ⟨G.lcaClass_nonempty_of_mem_lca2Verts hu, G.lcaClass_nonempty_of_mem_lca2Verts hv,
      fun p hp q hq ↦ mem_lcaRel.mpr ⟨(mem_lcaClass.mp hp).1, (mem_lcaClass.mp hq).1, u, v,
        (mem_lcaClass.mp hp).2, (mem_lcaClass.mp hq).2, huv⟩, fun r hr ↦ ?_⟩
    rcases mem_relDownSet.mp hr with ⟨hrS, hrall⟩
    rcases mem_relSupport_lcaRel_iff.mp hrS with ⟨hr2, w, hrw⟩
    rcases G.lcaClass_nonempty_of_mem_lca2Verts hu with ⟨p, hp⟩
    rcases mem_lcaRel.mp (hrall p hp) with ⟨_, _, w', u', hw', hu', hwu'⟩
    rw [G.isSetUniqueLCA_unique hw' hrw,
      G.isSetUniqueLCA_unique hu' (mem_lcaClass.mp hp).2] at hwu'
    exact mem_relDownSet.mpr ⟨hrS, fun q hq ↦ mem_lcaRel.mpr ⟨hr2, (mem_lcaClass.mp hq).1, w, v,
      hrw, (mem_lcaClass.mp hq).2, G.anc_trans hwu' huv⟩⟩

theorem mem_E_iff_of_isShortcutFree {G : DAG V} (hsf : G.IsShortcutFree)
    {u v : V} (hu : u ∈ G.V) (hv : v ∈ G.V) :
    (u, v) ∈ G.E ↔ G.StrictAnc v u ∧ ∀ w ∈ G.V, G.Anc v w → G.Anc w u → w = u ∨ w = v := by
  constructor
  · intro he
    refine ⟨G.strictAnc_of_mem_E he, fun w hwV hvw hwu ↦ ?_⟩
    by_cases hwu_eq : w = u
    · exact Or.inl hwu_eq
    · by_cases hwv_eq : w = v
      · exact Or.inr hwv_eq
      · exact (hsf u v ⟨he, w, hwV, ⟨hvw, Ne.symm hwv_eq⟩, ⟨hwu, hwu_eq⟩⟩).elim
  · rintro ⟨hstr, hmin⟩
    rcases (strictAnc_iff_transGen.mp hstr) with ⟨_, _, htr⟩
    rcases TransGen.head'_iff.mp htr with ⟨w, huw, hwv⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | hwv'
    · exact huw
    · have hwV : w ∈ G.V := G.snd_mem_V huw
      have hvw_str : G.StrictAnc v w := strictAnc_iff_transGen.mpr ⟨hv, hwV, hwv'⟩
      have hwu_str : G.StrictAnc w u := G.strictAnc_of_mem_E huw
      rcases hmin w hwV hvw_str.1 hwu_str.1 with rfl | rfl
      · exact (hwu_str.2 rfl).elim
      · exact (hvw_str.2 rfl).elim

theorem lcaClass_mem_relQuotientHasseArcs_iff {G : DAG V} {u v : V}
    (hu : u ∈ G.lca2Verts) (hv : v ∈ G.lca2Verts) :
    (G.lcaClass u, G.lcaClass v) ∈ relQuotientHasseArcs G.lcaRel ↔ (u, v) ∈ G.reg₂.E := by
  have huR : u ∈ G.reg₂.V := G.reg₂_V.symm ▸ hu
  have hvR : v ∈ G.reg₂.V := G.reg₂_V.symm ▸ hv
  rw [mem_relQuotientHasseArcs, G.reg₂.mem_E_iff_of_isShortcutFree G.reg₂_isShortcutFree huR hvR]
  have hQu : G.lcaClass u ∈ relQuotient G.lcaRel :=
    mem_relQuotient_lcaRel_iff.mpr ⟨u, hu, rfl⟩
  have hQv : G.lcaClass v ∈ relQuotient G.lcaRel :=
    mem_relQuotient_lcaRel_iff.mpr ⟨v, hv, rfl⟩
  simp only [hQu, hQv, true_and, G.relQuotientLe_lcaClass_iff hv hu,
    G.relQuotientLe_lcaClass_iff hu hv, strictAnc_iff, G.reg₂_anc_iff hv hu, reg₂_V]
  constructor
  · rintro ⟨hvu, hnuv, hmin⟩
    refine ⟨⟨hvu, fun heq ↦ hnuv (heq.symm ▸ G.anc_refl (G.lca2Verts_subset_V hu))⟩,
      fun w hw hvw hwu ↦ ?_⟩
    have hQw : G.lcaClass w ∈ relQuotient G.lcaRel :=
      mem_relQuotient_lcaRel_iff.mpr ⟨w, hw, rfl⟩
    have h1 : relQuotientLe G.lcaRel (G.lcaClass v) (G.lcaClass w) :=
      (G.relQuotientLe_lcaClass_iff hv hw).mpr ((G.reg₂_anc_iff hv hw).mp hvw)
    have h2 : relQuotientLe G.lcaRel (G.lcaClass w) (G.lcaClass u) :=
      (G.relQuotientLe_lcaClass_iff hw hu).mpr ((G.reg₂_anc_iff hw hu).mp hwu)
    rcases hmin (G.lcaClass w) hQw h1 h2 with hwuC | hwvC
    · exact Or.inl (G.lcaClass_injOn_lca2Verts hw hu hwuC)
    · exact Or.inr (G.lcaClass_injOn_lca2Verts hw hv hwvC)
  · rintro ⟨⟨hvu, hne⟩, hmin⟩
    refine ⟨hvu, fun huv ↦ hne (G.anc_antisymm hvu huv), fun D hQD h1 h2 ↦ ?_⟩
    rcases mem_relQuotient_lcaRel_iff.mp hQD with ⟨w, hw, rfl⟩
    have hvw : G.reg₂.Anc v w :=
      (G.reg₂_anc_iff hv hw).mpr ((G.relQuotientLe_lcaClass_iff hv hw).mp h1)
    have hwu : G.reg₂.Anc w u :=
      (G.reg₂_anc_iff hw hu).mpr ((G.relQuotientLe_lcaClass_iff hw hu).mp h2)
    rcases hmin w hw hvw hwu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Without assuming `[Infinite V]`, $\mathrm{Reg}_2(G)$ is isomorphic (relabeled along `Sum.inl`)
to the polynomial-size type-erased canonical DAG `sumCanonicalDAG G.lcaRel`. -/
theorem reg₂_leafMapIso_sumCanonicalDAG_lcaRel (G : DAG V) :
    G.reg₂.LeafMapIso (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty) Sum.inl := by
  classical
  have hQne := G.relQuotient_lcaRel_nonempty
  have hmemV : ∀ u : G.reg₂.V,
      relabelSumClass (G.lcaClass u.1) ∈ (sumCanonicalDAG G.lcaRel hQne).V := fun u ↦
    (mem_sumCanonicalDAG_V hQne).mpr
      ⟨G.lcaClass u.1, mem_relQuotient_lcaRel_iff.mpr ⟨u.1, G.reg₂_V ▸ u.2, rfl⟩, rfl⟩
  let f : G.reg₂.V → (sumCanonicalDAG G.lcaRel hQne).V :=
    fun u ↦ ⟨relabelSumClass (G.lcaClass u.1), hmemV u⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · have hu2 : u.1 ∈ G.lca2Verts := G.reg₂_V ▸ u.2
      have hv2 : v.1 ∈ G.lca2Verts := G.reg₂_V ▸ v.2
      have hCeq : G.lcaClass u.1 = G.lcaClass v.1 :=
        relabelSumClass_injective (Subtype.ext_iff.mp huv)
      exact Subtype.ext (G.lcaClass_injOn_lca2Verts hu2 hv2 hCeq)
    · rcases (mem_sumCanonicalDAG_V hQne).mp w.2 with ⟨C, hQC, hCw⟩
      rcases mem_relQuotient_lcaRel_iff.mp hQC with ⟨u, hu2, rfl⟩
      exact ⟨⟨u, G.reg₂_V.symm ▸ hu2⟩, Subtype.ext hCw⟩
  let φ : G.reg₂.V ≃ (sumCanonicalDAG G.lcaRel hQne).V := Equiv.ofBijective f hbij
  have hadj : ∀ u v : G.reg₂.V,
      (u.1, v.1) ∈ G.reg₂.E ↔ ((φ u).1, (φ v).1) ∈ (sumCanonicalDAG G.lcaRel hQne).E := by
    intro u v
    have hu2 : u.1 ∈ G.lca2Verts := G.reg₂_V ▸ u.2
    have hv2 : v.1 ∈ G.lca2Verts := G.reg₂_V ▸ v.2
    simp only [φ, Equiv.ofBijective_apply, f, ← G.lcaClass_mem_relQuotientHasseArcs_iff hu2 hv2,
      mem_sumCanonicalDAG_E]
    refine ⟨fun h ↦ ⟨G.lcaClass u.1, G.lcaClass v.1, h, rfl, rfl⟩,
      fun ⟨A, B, hAB, hAu, hBv⟩ ↦ ?_⟩
    rw [← relabelSumClass_injective hAu, ← relabelSumClass_injective hBv]
    exact hAB
  have hfix : ∀ x : G.reg₂.V, x.1 ∈ G.reg₂.leaves → (φ x).1 = Sum.inl x.1 := fun x hx ↦ by
    simp only [φ, Equiv.ofBijective_apply, f, G.lcaClass_leaf (G.reg₂_leaves ▸ hx),
      relabelSumClass_singleton_pairSet]
  have hleaves : ∀ y : V ⊕ Finset (Finset V),
      y ∈ (sumCanonicalDAG G.lcaRel hQne).leaves ↔ ∃ x ∈ G.reg₂.leaves, Sum.inl x = y := by
    intro y
    rw [mem_leaves, isLeaf_def]
    constructor
    · rintro ⟨hyV, hout0⟩
      let u := φ.symm ⟨y, hyV⟩
      have hφu : φ u = ⟨y, hyV⟩ := Equiv.apply_symm_apply φ _
      have huout : G.reg₂.outdeg u.1 = 0 := by
        rw [outdeg_eq_of_equiv φ hadj u, hφu]
        exact hout0
      have huL : u.1 ∈ G.reg₂.leaves := mem_leaves.mpr ⟨u.2, huout⟩
      have hy_eq : Sum.inl u.1 = y := (hfix u huL).symm.trans (congrArg Subtype.val hφu)
      exact ⟨u.1, huL, hy_eq⟩
    · rintro ⟨x, hxL, rfl⟩
      have hxV : x ∈ G.reg₂.V := G.reg₂.leaves_subset_V hxL
      have hφx : (φ ⟨x, hxV⟩).1 = Sum.inl x := hfix ⟨x, hxV⟩ hxL
      refine ⟨hφx ▸ (φ ⟨x, hxV⟩).2, ?_⟩
      rw [← hφx, ← outdeg_eq_of_equiv φ hadj ⟨x, hxV⟩]
      exact (mem_leaves.mp hxL).2
  exact ⟨hleaves, φ, hadj, hfix⟩

/-- For every DAG $G$, $\mathrm{Reg}_2(G)$ and the canonical DAG $\mathscr{G}_{\trianglelefteq_G}$
are isomorphic: $\mathrm{Reg}_2(G) \simeq \mathscr{G}_{\trianglelefteq_G}$. -/
theorem reg₂_iso_canonicalDAG_lcaRel [Infinite V] (G : DAG V) :
    G.reg₂.Iso (canonicalDAG G.lcaRel) := by
  have hQne := G.relQuotient_lcaRel_nonempty
  have hmemV : ∀ u : G.reg₂.V,
      relabelClass G.lcaRel (G.lcaClass u.1) ∈ (canonicalDAG G.lcaRel).V := fun u ↦
    (mem_canonicalDAG_V_of_nonempty hQne).mpr
      ⟨G.lcaClass u.1, mem_relQuotient_lcaRel_iff.mpr ⟨u.1, G.reg₂_V ▸ u.2, rfl⟩, rfl⟩
  let f : G.reg₂.V → (canonicalDAG G.lcaRel).V :=
    fun u ↦ ⟨relabelClass G.lcaRel (G.lcaClass u.1), hmemV u⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · have hu2 : u.1 ∈ G.lca2Verts := G.reg₂_V ▸ u.2
      have hv2 : v.1 ∈ G.lca2Verts := G.reg₂_V ▸ v.2
      have hCeq : G.lcaClass u.1 = G.lcaClass v.1 :=
        relabelClass_injective_on_relQuotient G.lcaRel
          (mem_relQuotient_lcaRel_iff.mpr ⟨u.1, hu2, rfl⟩)
          (mem_relQuotient_lcaRel_iff.mpr ⟨v.1, hv2, rfl⟩) (Subtype.ext_iff.mp huv)
      exact Subtype.ext (G.lcaClass_injOn_lca2Verts hu2 hv2 hCeq)
    · rcases (mem_canonicalDAG_V_of_nonempty hQne).mp w.2 with ⟨C, hQC, hCw⟩
      rcases mem_relQuotient_lcaRel_iff.mp hQC with ⟨u, hu2, rfl⟩
      exact ⟨⟨u, G.reg₂_V.symm ▸ hu2⟩, Subtype.ext hCw⟩
  let φ : G.reg₂.V ≃ (canonicalDAG G.lcaRel).V := Equiv.ofBijective f hbij
  have hadj : ∀ u v : G.reg₂.V,
      (u.1, v.1) ∈ G.reg₂.E ↔ ((φ u).1, (φ v).1) ∈ (canonicalDAG G.lcaRel).E := by
    intro u v
    have hu2 : u.1 ∈ G.lca2Verts := G.reg₂_V ▸ u.2
    have hv2 : v.1 ∈ G.lca2Verts := G.reg₂_V ▸ v.2
    simp only [φ, Equiv.ofBijective_apply, f, ← G.lcaClass_mem_relQuotientHasseArcs_iff hu2 hv2,
      mem_canonicalDAG_E_of_nonempty hQne]
    refine ⟨fun h ↦ ⟨G.lcaClass u.1, G.lcaClass v.1, h, rfl, rfl⟩,
      fun ⟨A, B, hAB, hAu, hBv⟩ ↦ ?_⟩
    rcases mem_relQuotientHasseArcs.mp hAB with ⟨hQA, hQB, _⟩
    have hA_eq := relabelClass_injective_on_relQuotient G.lcaRel hQA
      (mem_relQuotient_lcaRel_iff.mpr ⟨u.1, hu2, rfl⟩) hAu
    have hB_eq := relabelClass_injective_on_relQuotient G.lcaRel hQB
      (mem_relQuotient_lcaRel_iff.mpr ⟨v.1, hv2, rfl⟩) hBv
    rwa [← hA_eq, ← hB_eq]
  have hfix : ∀ x : G.reg₂.V, x.1 ∈ G.reg₂.leaves → (φ x).1 = x.1 := by
    intro x hx
    simp only [φ, Equiv.ofBijective_apply, f, G.lcaClass_leaf (G.reg₂_leaves ▸ hx),
      relabelClass_singleton_pairSet]
  have hleaves : G.reg₂.leaves = (canonicalDAG G.lcaRel).leaves := by
    ext x
    rw [mem_leaves, mem_leaves, isLeaf_def, isLeaf_def]
    constructor
    · rintro ⟨hxV, hout0⟩
      have hφx : (φ ⟨x, hxV⟩).1 = x := hfix ⟨x, hxV⟩ (mem_leaves.mpr ⟨hxV, hout0⟩)
      refine ⟨hφx ▸ (φ ⟨x, hxV⟩).2, ?_⟩
      rw [← hφx, ← outdeg_eq_of_equiv φ hadj ⟨x, hxV⟩]
      exact hout0
    · rintro ⟨hxV, hout0⟩
      let u := φ.symm ⟨x, hxV⟩
      have hφu : φ u = ⟨x, hxV⟩ := Equiv.apply_symm_apply φ ⟨x, hxV⟩
      have huout : G.reg₂.outdeg u.1 = 0 := by
        rw [outdeg_eq_of_equiv φ hadj u, hφu]
        exact hout0
      have hux : u.1 = x :=
        (hfix u (mem_leaves.mpr ⟨u.2, huout⟩)).symm.trans (congrArg Subtype.val hφu)
      exact hux ▸ ⟨u.2, huout⟩
  exact ⟨hleaves, φ, hadj, hfix⟩

/-- The leaf set of $\mathscr{G}_{\trianglelefteq_G}$ equals $\mathrm{leaves}(G)$. -/
@[simp]
theorem canonicalDAG_lcaRel_leaves [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).leaves = G.leaves :=
  G.reg₂_iso_canonicalDAG_lcaRel.1.symm.trans G.reg₂_leaves

/-- If $G$ is a DAG on $X$, then $\mathscr{G}_{\trianglelefteq_G}$ is a DAG on $X$. -/
theorem canonicalDAG_lcaRel_isOn [Infinite V] {G : DAG V} {X : Finset V} (hG : G.IsOn X) :
    (canonicalDAG G.lcaRel).IsOn X :=
  G.reg₂_iso_canonicalDAG_lcaRel.isOn_iff.mp (G.reg₂_isOn hG)

/-- For every DAG $G$, $\mathscr{G}_{\trianglelefteq_G}$ is phylogenetic. -/
theorem canonicalDAG_lcaRel_isPhylogenetic [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).IsPhylogenetic :=
  G.reg₂_iso_canonicalDAG_lcaRel.isPhylogenetic_iff.mp G.reg₂_isPhylogenetic

/-- For every DAG $G$, $\mathscr{G}_{\trianglelefteq_G}$ is 2-lca-relevant. -/
theorem canonicalDAG_lcaRel_isTwoLCARelevant [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).IsTwoLCARelevant :=
  G.reg₂_iso_canonicalDAG_lcaRel.isTwoLCARelevant_iff.mp G.reg₂_isTwoLCARelevant

/-- For every DAG $G$, $\mathscr{G}_{\trianglelefteq_G}$ is regular. -/
theorem canonicalDAG_lcaRel_isRegular [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).IsRegular :=
  G.reg₂_iso_canonicalDAG_lcaRel.isRegular_iff.mp G.reg₂_isRegular

/-- For every DAG $G$, $\mathfrak{C}(\mathscr{G}_{\trianglelefteq_G}) =
\mathfrak{C}^{\mathfrak{lca}_2}(G)$. -/
@[simp]
theorem canonicalDAG_lcaRel_clusters_eq [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).clusters = G.lca2Clusters :=
  G.reg₂_iso_canonicalDAG_lcaRel.clusters_eq.symm.trans G.reg₂_clusters

/-- For every DAG $G$, $\mathscr{G}_{\trianglelefteq_G} \approx
\mathscr{H}(\mathfrak{C}^{\mathfrak{lca}_2}(G), \subseteq)$. -/
theorem canonicalDAG_lcaRel_graphIso_hasse [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).GraphIso
      (subsetHasseDAG G.lca2Clusters G.lca2Clusters_nonempty) := by
  have h1 := G.canonicalDAG_lcaRel_isRegular.graphIso_clusterHasseDAG
  have h2 : (canonicalDAG G.lcaRel).clusterHasseDAG =
      subsetHasseDAG G.lca2Clusters G.lca2Clusters_nonempty := by
    ext A <;> simp [clusterHasseDAG_def]
  rwa [h2] at h1

/-- Polynomial-time size bound $|V(\mathrm{Reg}_2(G))| \le |V(G)|$ and
$|V(\mathrm{Reg}_2(G))| \le |\mathcal{P}_2(\mathrm{leaves}(G))|$. -/
theorem reg₂_card_V_le (G : DAG V) :
    G.reg₂.V.card ≤ G.V.card ∧ G.reg₂.V.card ≤ (pairs2 G.leaves).card := by
  classical
  rw [reg₂_V]
  refine ⟨card_le_card G.lca2Verts_subset_V, ?_⟩
  refine card_le_card_of_surjOn (fun p ↦
    if h : ∃ u ∈ G.lca2Verts, G.IsSetUniqueLCA p u then h.choose else G.v_nonempty.choose) ?_
  intro u hu
  rcases G.lcaClass_nonempty_of_mem_lca2Verts hu with ⟨p, hp⟩
  rcases mem_lcaClass.mp hp with ⟨hp2, hpu⟩
  have hex : ∃ w ∈ G.lca2Verts, G.IsSetUniqueLCA p w := ⟨u, hu, hpu⟩
  refine ⟨p, hp2, ?_⟩
  dsimp only
  split_ifs
  exact G.isSetUniqueLCA_unique hex.choose_spec.2 hpu

/-- Polynomial-time size bound $|V(\mathscr{G}_{\trianglelefteq_G})| \le
|\mathcal{P}_2(\mathrm{leaves}(G))| \le |\mathrm{leaves}(G)|^2$. -/
theorem canonicalDAG_lcaRel_card_V_le [Infinite V] (G : DAG V) :
    (canonicalDAG G.lcaRel).V.card ≤ (pairs2 G.leaves).card ∧
      (pairs2 G.leaves).card ≤ G.leaves.card * G.leaves.card := by
  rcases G.reg₂_iso_canonicalDAG_lcaRel with ⟨_, φ, _, _⟩
  have hcard : (canonicalDAG G.lcaRel).V.card = G.reg₂.V.card := by
    simpa using (Fintype.card_congr φ.symm)
  rw [hcard]
  exact ⟨G.reg₂_card_V_le.2, by simpa [sq] using card_pairs2_le G.leaves⟩

/-- Polynomial size bounds for `sumCanonicalDAG G.lcaRel` without `[Infinite V]`:
$|V| \le |\mathcal{P}_2(\mathrm{leaves}(G))| \le |\mathrm{leaves}(G)|^2$ and
$|E| \le |\mathrm{leaves}(G)|^4$. -/
theorem sumCanonicalDAG_lcaRel_card_bounds (G : DAG V) :
    (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).V.card ≤ (pairs2 G.leaves).card ∧
      (pairs2 G.leaves).card ≤ G.leaves.card ^ 2 ∧
      (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).E.card ≤ G.leaves.card ^ 4 := by
  classical
  have hiso := G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel
  have hV : (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).V.card ≤
      (pairs2 G.leaves).card := by
    rw [hiso.card_V_eq]
    exact G.reg₂_card_V_le.2
  have hP2 : (pairs2 G.leaves).card ≤ G.leaves.card ^ 2 := card_pairs2_le G.leaves
  have hV2 : (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).V.card ≤
      G.leaves.card ^ 2 := hV.trans hP2
  let K := sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty
  have hE_le : K.E.card ≤ K.V.card ^ 2 := by
    calc
      K.E.card ≤ (K.V ×ˢ K.V).card :=
        card_le_card fun e he ↦ mem_product.mpr ⟨K.fst_mem_V he, K.snd_mem_V he⟩
      _ = K.V.card ^ 2 := by rw [card_product, sq]
  have hE : K.E.card ≤ G.leaves.card ^ 4 := by
    calc
      K.E.card ≤ K.V.card ^ 2 := hE_le
      _ ≤ (G.leaves.card ^ 2) ^ 2 := Nat.pow_le_pow_left hV2 2
      _ = G.leaves.card ^ 4 := by rw [← Nat.pow_mul]
  exact ⟨hV, hP2, hE⟩

/-- Combined statement of `\label{prop:some-properties}`: for every DAG $G$ on $X$, both
$\mathrm{Reg}_2(G)$ and $\mathscr{G}_{\trianglelefteq_G}$ are phylogenetic, 2-lca-relevant, and
regular DAGs on $X$, with polynomial size bounds $|V(\mathrm{Reg}_2(G))| \le |V(G)|$ and
$|V(\mathscr{G}_{\trianglelefteq_G})| \le |\mathcal{P}_2(X)| \le |X|^2$. -/
theorem reg₂_and_canonicalDAG_properties [Infinite V] {G : DAG V} {X : Finset V}
    (hG : G.IsOn X) :
    (G.reg₂.IsOn X ∧ G.reg₂.IsPhylogenetic ∧ G.reg₂.IsTwoLCARelevant ∧ G.reg₂.IsRegular ∧
      G.reg₂.V.card ≤ G.V.card ∧ G.reg₂.V.card ≤ (pairs2 X).card) ∧
    ((canonicalDAG G.lcaRel).IsOn X ∧ (canonicalDAG G.lcaRel).IsPhylogenetic ∧
      (canonicalDAG G.lcaRel).IsTwoLCARelevant ∧ (canonicalDAG G.lcaRel).IsRegular ∧
      (canonicalDAG G.lcaRel).V.card ≤ (pairs2 X).card ∧ (pairs2 X).card ≤ X.card * X.card) := by
  have h1 := G.reg₂_card_V_le
  have h2 := G.canonicalDAG_lcaRel_card_V_le
  rw [hG] at h1 h2
  exact ⟨⟨G.reg₂_isOn hG, G.reg₂_isPhylogenetic, G.reg₂_isTwoLCARelevant, G.reg₂_isRegular,
      h1.1, h1.2⟩,
    ⟨G.canonicalDAG_lcaRel_isOn hG, G.canonicalDAG_lcaRel_isPhylogenetic,
      G.canonicalDAG_lcaRel_isTwoLCARelevant, G.canonicalDAG_lcaRel_isRegular, h2.1, h2.2⟩⟩

/-- Combined statement of `\label{thm:cluster-iso-of-canG_NEW}`: for every DAG $G$ on $X$,
$\mathfrak{C}(\mathscr{G}_{\trianglelefteq_G}) = \mathfrak{C}^{\mathfrak{lca}_2}(G)$,
$\mathrm{Reg}_2(G) \simeq \mathscr{G}_{\trianglelefteq_G} \approx
\mathscr{H}(\mathfrak{C}^{\mathfrak{lca}_2}(G), \subseteq)$, and
$|V(\mathscr{G}_{\trianglelefteq_G})| \le |\mathcal{P}_2(X)| \le |X|^2$. -/
theorem cluster_iso_of_canonicalDAG [Infinite V] {G : DAG V} {X : Finset V} (hG : G.IsOn X) :
    (canonicalDAG G.lcaRel).clusters = G.lca2Clusters ∧
      G.reg₂.Iso (canonicalDAG G.lcaRel) ∧
      (canonicalDAG G.lcaRel).GraphIso (subsetHasseDAG G.lca2Clusters G.lca2Clusters_nonempty) ∧
      (canonicalDAG G.lcaRel).V.card ≤ (pairs2 X).card ∧
      (pairs2 X).card ≤ X.card * X.card := by
  have h2 := G.canonicalDAG_lcaRel_card_V_le
  rw [hG] at h2
  exact ⟨G.canonicalDAG_lcaRel_clusters_eq, G.reg₂_iso_canonicalDAG_lcaRel,
    G.canonicalDAG_lcaRel_graphIso_hasse, h2.1, h2.2⟩

end DAG
end Papers.arxiv_2606_16963
