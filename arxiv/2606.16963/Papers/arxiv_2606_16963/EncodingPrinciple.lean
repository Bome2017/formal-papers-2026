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

public import Papers.arxiv_2606_16963.LevelOneNetworks

/-!
# The General Encoding Principle and Polynomial-Time Reconstruction

This module formalizes Section 4's canonical-DAG corollaries and the entire Section 5 encoding
principle of Marc Hellmuth, Anna Lindeberg, and Vincent Moulton,
*Encoding Phylogenetic Networks with Least Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Tree and level-1 canonical-DAG equivalences**:
   `HasPropertyL.isWeakHierarchy`, `DAG.IsTree.isHierarchy_clusters`,
   `DAG.IsRegular.isTree_of_isHierarchy`, `DAG.canon_trees_tfae`,
   `DAG.canon_trees_sumCanonicalDAG_tfae`,
   `DAG.IsRegular.isLevelOne_of_isClosedClusterFamily_of_hasPropertyL`,
   `DAG.canon_lvl1_tfae`, and `DAG.canon_lvl1_sumCanonicalDAG_tfae`.
2. **General encoding principle**:
   `DAG.LeafMapIso.toIso_of_injective`, `DAG.lcaRel_eq_and_reg₂_iso`,
   `isEncodedByRel_of_reg₂_iso_imp_iso`, `isEncodedByRel_of_reg₂_iso_self`, and
   `isEncodedByRel_shortcutFree_twoLCARelevant`.
3. **Trees and regular level-1 networks**:
   `DAG.IsTreeChild.exists_tree_leaf`,
   `DAG.isRegular_of_isStrongPhylogenetic_isShortcutFree_isTreeChild`,
   `DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne`,
   `DAG.IsTree.isTwoLCARelevant_of_isPhylogenetic`,
   `DAG.IsLevelOne.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree`,
   `isEncodedByRel_phylogenetic_trees`, `isEncodedByRel_regular_levelOne`,
   `isEncodedByRel_strongPhylogenetic_shortcutFree_levelOne`, and `cor_treeLvl1_relG`.
4. **Regular networks with binary clustering systems or closed weak hierarchies**:
   `isBinaryClusterFamily_of_isClosedClusterFamily_of_isWeakHierarchy`,
   `DAG.IsRegular.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily`,
   `isEncodedByRel_regular_binary_clusters`, `isEncodedByRel_regular_closed_weakHierarchy`,
   `cor_regular_binary_encoded`, and `poly_reconstruct_from_lcaRel`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{cor:canon-trees}`, `\label{thm:poly-from-rel}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

section EncodingPrinciple
variable {V : Type*}

/-- Every clustering system on $X$ satisfying property `(L)` is a weak hierarchy. -/
theorem HasPropertyL.isWeakHierarchy [DecidableEq V] {X : Finset V} {C : Finset (Finset V)}
    (hCF : IsClusterFamily X C) (hPL : HasPropertyL C) :
    IsWeakHierarchy X C := by
  refine ⟨hCF, fun C₁ hC₁ C₂ hC₂ C₃ hC₃ ↦ ?_⟩
  by_cases h12 : (C₁ ∩ C₂).Nonempty
  · by_cases h13 : (C₁ ∩ C₃).Nonempty
    · by_cases hsub12 : C₁ ⊆ C₂
      · exact Or.inr (Or.inl (by rw [inter_eq_left.mpr hsub12]))
      · by_cases hsub21 : C₂ ⊆ C₁
        · exact Or.inr (Or.inr (by rw [inter_eq_right.mpr hsub21]))
        · by_cases hsub13 : C₁ ⊆ C₃
          · exact Or.inl (inter_eq_left.mpr (inter_subset_left.trans hsub13))
          · by_cases hsub31 : C₃ ⊆ C₁
            · refine Or.inr (Or.inr (Subset.antisymm
                (inter_subset_inter inter_subset_right Subset.rfl) fun x hx ↦ ?_))
              rcases mem_inter.mp hx with ⟨hx2, hx3⟩
              exact mem_inter.mpr ⟨mem_inter.mpr ⟨hsub31 hx3, hx2⟩, hx3⟩
            · have hEq := hPL C₁ hC₁ C₂ hC₂ C₃ hC₃
                (setsOverlap_iff.mpr ⟨h12, hsub12, hsub21⟩)
                (setsOverlap_iff.mpr ⟨h13, hsub13, hsub31⟩)
              exact Or.inl (inter_eq_left.mpr (hEq ▸ inter_subset_right))
    · rw [not_nonempty_iff_eq_empty] at h13
      refine Or.inr (Or.inl ?_)
      rw [h13]
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hx13 : x ∈ C₁ ∩ C₃ :=
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
      rw [h13] at hx13
      exact notMem_empty x hx13
  · rw [not_nonempty_iff_eq_empty] at h12
    exact Or.inl (by rw [h12, empty_inter])

namespace DAG

/-! ### 1. Canonical DAG Equivalences for Trees and Level-1 Networks -/

private lemma IsTree.anc_comparable_of_anc {T : DAG V} (hT : T.IsTree)
    {x u v : V} (hxu : T.Anc x u) (hxv : T.Anc x v) :
    T.Anc u v ∨ T.Anc v u := by
  classical
  have hxV : x ∈ T.V := hxu.1
  have huV : u ∈ T.V := hxu.2.1
  have hvV : v ∈ T.V := hxv.2.1
  have hpath1 := hxu.2.2
  have hpath2 := hxv.2.2
  clear hxu hxv
  induction hpath1 generalizing v with
  | refl => exact Or.inl ⟨hxV, hvV, hpath2⟩
  | @tail p y hup hpy ih =>
    rcases ReflTransGen.cases_tail hpath2 with rfl | ⟨q, hvq, hqy⟩
    · exact Or.inr ⟨hvV, huV, hup.tail hpy⟩
    · have hyV : y ∈ T.V := T.snd_mem_V hpy
      have hnot_hyb : ¬ T.IsHybrid y := hT.2 y hyV
      have hpq : p = q := by
        by_contra hne
        have hsub : ({p, q} : Finset V) ⊆ T.inNeighbors y := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inNeighbors.mpr hpy
          · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hqy
        have hcard : 2 ≤ T.indeg y := (card_pair hne).symm.le.trans (card_le_card hsub)
        exact hnot_hyb ⟨hyV, hcard⟩
      subst hpq
      exact ih (T.fst_mem_V hpy) hvV hvq

/-- The cluster system of any rooted tree is a hierarchy (`\cite[Thm~3.5.2]{sem-ste-03a}`). -/
theorem IsTree.isHierarchy_clusters [DecidableEq V] {T : DAG V} (hT : T.IsTree) :
    IsHierarchy T.leaves T.clusters := by
  refine ⟨hT.1.isClusterFamily_clusters, fun A hA B hB hov ↦ ?_⟩
  rcases mem_clusters.mp hA with ⟨u, _, rfl⟩
  rcases mem_clusters.mp hB with ⟨v, _, rfl⟩
  rcases hov.1 with ⟨x, hx⟩
  rcases mem_inter.mp hx with ⟨hxu, hxv⟩
  rcases hT.anc_comparable_of_anc (mem_cluster.mp hxu).2 (mem_cluster.mp hxv).2 with huv | hvu
  · exact hov.2.1 (inter_eq_left.mpr (T.cluster_mono huv))
  · exact hov.2.2 (inter_eq_right.mpr (T.cluster_mono hvu))

/-- Any regular DAG whose clustering system is a hierarchy is a rooted tree
(`\cite[Cor~9]{Hellmuth2023}`). -/
theorem IsRegular.isTree_of_isHierarchy [DecidableEq V] {T : DAG V} (hreg : T.IsRegular)
    (hHier : IsHierarchy T.leaves T.clusters) :
    T.IsTree := by
  refine ⟨hreg.isNetwork_iff_leaves_mem_clusters.mpr hHier.1.2.2.2, fun v hvV hHyb ↦ ?_⟩
  obtain ⟨p, hp_in⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) hHyb.2)
  have hpv : (p, v) ∈ T.E := mem_inNeighbors.mp hp_in
  have hpos_q : 0 < ((T.inNeighbors v).erase p).card := by
    rw [card_erase_of_mem hp_in]
    change 0 < T.indeg v - 1
    have := hHyb.2
    omega
  obtain ⟨q, hq_er⟩ := card_pos.mp hpos_q
  rcases mem_erase.mp hq_er with ⟨hqp, hq_in⟩
  have hqv : (q, v) ∈ T.E := mem_inNeighbors.mp hq_in
  have hpV : p ∈ T.V := T.fst_mem_V hpv
  have hqV : q ∈ T.V := T.fst_mem_V hqv
  rcases T.cluster_nonempty hvV with ⟨x, hx⟩
  have hne_inter : (T.cluster p ∩ T.cluster q).Nonempty :=
    ⟨x, mem_inter.mpr ⟨T.cluster_mono (T.anc_of_mem_E hpv) hx,
      T.cluster_mono (T.anc_of_mem_E hqv) hx⟩⟩
  have hSubCases : T.cluster p ⊆ T.cluster q ∨ T.cluster q ⊆ T.cluster p := by
    by_contra hno
    push Not at hno
    exact hHier.2 (T.cluster p) (mem_clusters.mpr ⟨p, hpV, rfl⟩)
      (T.cluster q) (mem_clusters.mpr ⟨q, hqV, rfl⟩)
      ⟨hne_inter, fun h ↦ hno.1 (inter_eq_left.mp h), fun h ↦ hno.2 (inter_eq_right.mp h)⟩
  rcases hSubCases with hpqC | hqpC
  · have hpq : T.Anc p q := (hreg.anc_iff_cluster_subset hpV hqV).mpr hpqC
    exact hreg.isShortcutFree q v ⟨hqv, p, hpV, T.strictAnc_of_mem_E hpv, ⟨hpq, Ne.symm hqp⟩⟩
  · have hqp' : T.Anc q p := (hreg.anc_iff_cluster_subset hqV hpV).mpr hqpC
    exact hreg.isShortcutFree p v ⟨hpv, q, hqV, T.strictAnc_of_mem_E hqv, ⟨hqp', hqp⟩⟩

/-- For every DAG $G$, the following are equivalent:
(1) $\mathrm{Reg}_2(G)$ is a tree;
(2) $\mathscr{G}_{\trianglelefteq_G}$ is a tree;
(3) $\mathfrak{C}^{\mathfrak{lca}_2}(G)$ is a hierarchy on $\mathrm{leaves}(G)$. -/
theorem canon_trees_tfae [Infinite V] [DecidableEq V] (G : DAG V) :
    List.TFAE [
      G.reg₂.IsTree,
      (canonicalDAG G.lcaRel).IsTree,
      IsHierarchy G.leaves G.lca2Clusters
    ] := by
  tfae_have 1 ↔ 2 := G.reg₂_iso_canonicalDAG_lcaRel.isTree_iff
  tfae_have 1 → 3 := fun hT ↦ by
    have hH := hT.isHierarchy_clusters
    rwa [G.reg₂_leaves, G.reg₂_clusters] at hH
  tfae_have 3 → 1 := fun hH ↦ by
    have hH' : IsHierarchy G.reg₂.leaves G.reg₂.clusters := by
      rwa [G.reg₂_leaves, G.reg₂_clusters]
    exact G.reg₂_isRegular.isTree_of_isHierarchy hH'
  tfae_finish

/-- Without `[Infinite V]`, `sumCanonicalDAG G.lcaRel` satisfies the tree characterization of
`\label{cor:canon-trees}`. -/
theorem canon_trees_sumCanonicalDAG_tfae [DecidableEq V] (G : DAG V) :
    List.TFAE [
      G.reg₂.IsTree,
      (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).IsTree,
      IsHierarchy G.leaves G.lca2Clusters
    ] := by
  tfae_have 1 ↔ 2 := G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel.isTree_iff
  tfae_have 1 → 3 := fun hT ↦ by
    have hH := hT.isHierarchy_clusters
    rwa [G.reg₂_leaves, G.reg₂_clusters] at hH
  tfae_have 3 → 1 := fun hH ↦ by
    have hH' : IsHierarchy G.reg₂.leaves G.reg₂.clusters := by
      rwa [G.reg₂_leaves, G.reg₂_clusters]
    exact G.reg₂_isRegular.isTree_of_isHierarchy hH'
  tfae_finish

private def InOverlapClass [DecidableEq V] (N : DAG V) (h v : V) : Prop :=
  v ∈ N.V ∧ ∃ w ∈ N.V, SetsOverlap (N.cluster v) (N.cluster w) ∧
    N.cluster v ∩ N.cluster w = N.cluster h

private lemma inOverlapClass_unique [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hPL : HasPropertyL N.clusters)
    {h₁ h₂ v : V} (hh₁ : h₁ ∈ N.V) (hh₂ : h₂ ∈ N.V)
    (hv₁ : InOverlapClass N h₁ v) (hv₂ : InOverlapClass N h₂ v) :
    h₁ = h₂ := by
  rcases hv₁ with ⟨hvV, w₁, hw₁V, hov₁, hEq₁⟩
  rcases hv₂ with ⟨_, w₂, hw₂V, hov₂, hEq₂⟩
  have hInt := hPL (N.cluster v) (mem_clusters.mpr ⟨v, hvV, rfl⟩)
    (N.cluster w₁) (mem_clusters.mpr ⟨w₁, hw₁V, rfl⟩)
    (N.cluster w₂) (mem_clusters.mpr ⟨w₂, hw₂V, rfl⟩) hov₁ hov₂
  exact hreg.1 h₁ hh₁ h₂ hh₂ (hEq₁.symm.trans (hInt.trans hEq₂))

private lemma strictAnc_of_inOverlapClass [DecidableEq V] {N : DAG V} (hreg : N.IsRegular)
    {h v : V} (hhV : h ∈ N.V) (hv : InOverlapClass N h v) :
    N.StrictAnc h v := by
  rcases hv with ⟨hvV, w, _, hov, hEq⟩
  have hSub : N.cluster h ⊆ N.cluster v := hEq ▸ inter_subset_left
  refine ⟨(hreg.anc_iff_cluster_subset hhV hvV).mpr hSub, fun heq ↦ ?_⟩
  subst heq
  exact (setsOverlap_iff.mp hov).2.1 (hEq ▸ inter_subset_right)

private lemma parent_inOverlapClass_of_isHybrid [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hCl : IsClosedClusterFamily N.leaves N.clusters)
    {h p : V} (hHyb : N.IsHybrid h) (hph : (p, h) ∈ N.E) :
    ∃ q ∈ N.V, q ≠ p ∧ (q, h) ∈ N.E ∧ SetsOverlap (N.cluster p) (N.cluster q) ∧
      N.cluster p ∩ N.cluster q = N.cluster h ∧ InOverlapClass N h p := by
  have hhV : h ∈ N.V := hHyb.1
  have hp_in : p ∈ N.inNeighbors h := mem_inNeighbors.mpr hph
  have hpos_q : 0 < ((N.inNeighbors h).erase p).card := by
    rw [card_erase_of_mem hp_in]
    change 0 < N.indeg h - 1
    have := hHyb.2
    omega
  obtain ⟨q, hq_er⟩ := card_pos.mp hpos_q
  rcases mem_erase.mp hq_er with ⟨hqp, hq_in⟩
  have hqh : (q, h) ∈ N.E := mem_inNeighbors.mp hq_in
  have hpV : p ∈ N.V := N.fst_mem_V hph
  have hqV : q ∈ N.V := N.fst_mem_V hqh
  rcases N.cluster_nonempty hhV with ⟨x, hx⟩
  have hSub_h : N.cluster h ⊆ N.cluster p ∩ N.cluster q :=
    subset_inter (N.cluster_mono (N.anc_of_mem_E hph)) (N.cluster_mono (N.anc_of_mem_E hqh))
  have hne_inter : (N.cluster p ∩ N.cluster q).Nonempty := ⟨x, hSub_h hx⟩
  have hnot_pq : ¬ N.cluster p ⊆ N.cluster q := fun hpqC ↦
    hreg.isShortcutFree q h
      ⟨hqh, p, hpV, N.strictAnc_of_mem_E hph,
        ⟨(hreg.anc_iff_cluster_subset hpV hqV).mpr hpqC, Ne.symm hqp⟩⟩
  have hnot_qp : ¬ N.cluster q ⊆ N.cluster p := fun hqpC ↦
    hreg.isShortcutFree p h
      ⟨hph, q, hqV, N.strictAnc_of_mem_E hqh,
        ⟨(hreg.anc_iff_cluster_subset hqV hpV).mpr hqpC, hqp⟩⟩
  have hov : SetsOverlap (N.cluster p) (N.cluster q) :=
    setsOverlap_iff.mpr ⟨hne_inter, hnot_pq, hnot_qp⟩
  have hInterC : N.cluster p ∩ N.cluster q ∈ N.clusters :=
    hCl.2 (N.cluster p) (mem_clusters.mpr ⟨p, hpV, rfl⟩)
      (N.cluster q) (mem_clusters.mpr ⟨q, hqV, rfl⟩) hne_inter
  have hHasse := mem_subsetHasseArcs.mp ((hreg.2 p hpV h hhV).mp hph)
  have hEq : N.cluster p ∩ N.cluster q = N.cluster h := by
    rcases hHasse.2.2.2 (N.cluster p ∩ N.cluster q) hInterC hSub_h inter_subset_left with h1 | h2
    · exact (hnot_pq (inter_eq_left.mp h1)).elim
    · exact h2
  exact ⟨q, hqV, hqp, hqh, hov, hEq, ⟨hpV, q, hqV, hov, hEq⟩⟩

private def InZone [DecidableEq V] (N : DAG V) (h z : V) : Prop :=
  z ∈ N.V ∧ ∃ v, InOverlapClass N h v ∧ N.Anc z v

private lemma inZone_hybrid_self [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hCl : IsClosedClusterFamily N.leaves N.clusters)
    {h : V} (hHyb : N.IsHybrid h) :
    InZone N h h := by
  obtain ⟨p, hp_in⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) hHyb.2)
  have hph : (p, h) ∈ N.E := mem_inNeighbors.mp hp_in
  obtain ⟨_, _, _, _, _, _, hpOv⟩ := parent_inOverlapClass_of_isHybrid hreg hCl hHyb hph
  exact ⟨hHyb.1, p, hpOv, N.anc_of_mem_E hph⟩

private lemma exists_zone_apex [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hCl : IsClosedClusterFamily N.leaves N.clusters)
    {h : V} (hHyb : N.IsHybrid h) :
    ∃ r_h ∈ N.V,
      (∀ v, InOverlapClass N h v → N.Anc v r_h) ∧
      (∀ u ∈ N.V, (∀ v, InOverlapClass N h v → N.cluster v ⊆ N.cluster u) → N.Anc r_h u) ∧
      ¬ InZone N h r_h := by
  classical
  let U := N.V.filter (fun u ↦ ∀ v, InOverlapClass N h v → N.cluster v ⊆ N.cluster u)
  rcases mem_clusters.mp hCl.1.2.2.2 with ⟨ρ, hρV, hρC⟩
  have hρU : ρ ∈ U := mem_filter.mpr ⟨hρV, fun v _ ↦ hρC ▸ N.cluster_subset_leaves v⟩
  obtain ⟨_, vp, hvpOv, _⟩ := inZone_hybrid_self hreg hCl hHyb
  have hvp_sub : N.cluster h ⊆ N.cluster vp :=
    N.cluster_mono (strictAnc_of_inOverlapClass hreg hHyb.1 hvpOv).1
  have hInterU : ∀ G : Finset V, G ⊆ U → G.Nonempty →
      ∃ m ∈ U, ∀ u ∈ G, N.cluster m ⊆ N.cluster u := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _ hne; exact (not_nonempty_empty hne).elim
    | @insert a G' _ ih =>
      intro hsub _
      have haU : a ∈ U := hsub (mem_insert_self a G')
      by_cases hG' : G'.Nonempty
      · obtain ⟨m, hmU, hmAll⟩ := ih ((subset_insert a G').trans hsub) hG'
        rcases mem_filter.mp haU with ⟨haV, haAll⟩
        rcases mem_filter.mp hmU with ⟨hmV, hmOv⟩
        rcases N.cluster_nonempty hHyb.1 with ⟨x, hx⟩
        have hne_inter : (N.cluster a ∩ N.cluster m).Nonempty :=
          ⟨x, mem_inter.mpr ⟨hvp_sub.trans (haAll vp hvpOv) hx,
            hvp_sub.trans (hmOv vp hvpOv) hx⟩⟩
        have hInterC : N.cluster a ∩ N.cluster m ∈ N.clusters :=
          hCl.2 (N.cluster a) (mem_clusters.mpr ⟨a, haV, rfl⟩)
            (N.cluster m) (mem_clusters.mpr ⟨m, hmV, rfl⟩) hne_inter
        rcases mem_clusters.mp hInterC with ⟨m', hm'V, hm'Eq⟩
        refine ⟨m', mem_filter.mpr ⟨hm'V, fun v hv ↦ hm'Eq ▸ subset_inter (haAll v hv) (hmOv v hv)⟩,
          fun u hu ↦ ?_⟩
        rw [hm'Eq]
        rcases mem_insert.mp hu with rfl | huG'
        · exact inter_subset_left
        · exact inter_subset_right.trans (hmAll u huG')
      · rw [not_nonempty_iff_eq_empty] at hG'
        subst hG'
        exact ⟨a, haU, fun u hu ↦ mem_singleton.mp hu ▸ Subset.rfl⟩
  obtain ⟨r_h, hrhU, hrhMin⟩ := hInterU U Subset.rfl ⟨ρ, hρU⟩
  rcases mem_filter.mp hrhU with ⟨hrhV, hrhAll⟩
  have hAnc_v : ∀ v, InOverlapClass N h v → N.Anc v r_h := fun v hv ↦
    (hreg.anc_iff_cluster_subset hv.1 hrhV).mpr (hrhAll v hv)
  refine ⟨r_h, hrhV, hAnc_v, fun u huV huAll ↦
    (hreg.anc_iff_cluster_subset hrhV huV).mpr (hrhMin u (mem_filter.mpr ⟨huV, huAll⟩)), ?_⟩
  rintro ⟨_, v, hvOv, hrh_v⟩
  have hrv_eq : r_h = v := N.anc_antisymm hrh_v (hAnc_v v hvOv)
  subst hrv_eq
  rcases hvOv with ⟨_, w, hwV, hov, hEq⟩
  have hwOv : InOverlapClass N h w :=
    ⟨hwV, r_h, hrhV, setsOverlap_comm.mp hov, inter_comm (N.cluster r_h) (N.cluster w) ▸ hEq⟩
  exact (setsOverlap_iff.mp hov).2.2 (hrhAll w hwOv)

private lemma zone_cut_eq_apex [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hPL : HasPropertyL N.clusters)
    {h r_h a b : V} (hhV : h ∈ N.V) (hrhV : r_h ∈ N.V)
    (hAnc_v : ∀ v, InOverlapClass N h v → N.Anc v r_h)
    (hrhMin : ∀ u ∈ N.V, (∀ v, InOverlapClass N h v → N.cluster v ⊆ N.cluster u) → N.Anc r_h u)
    (hrhNot : ¬ InZone N h r_h)
    (hab : (a, b) ∈ N.E) (haNot : ¬ InZone N h a) (hbZone : InZone N h b) :
    a = r_h := by
  have haV : a ∈ N.V := N.fst_mem_V hab
  have hbV : b ∈ N.V := N.snd_mem_V hab
  have hSub_of_inter : ∀ u, InOverlapClass N h u →
      (N.cluster u ∩ N.cluster a).Nonempty → N.cluster u ⊆ N.cluster a := by
    intro u huOv hne
    have hnot_au : ¬ N.cluster a ⊆ N.cluster u := fun hau ↦
      haNot ⟨haV, u, huOv, (hreg.anc_iff_cluster_subset haV huOv.1).mpr hau⟩
    by_contra hnot_ua
    have hov_ua : SetsOverlap (N.cluster u) (N.cluster a) :=
      setsOverlap_iff.mpr ⟨hne, hnot_ua, hnot_au⟩
    rcases huOv with ⟨huV, w, hwV, hov_uw, hEq_uw⟩
    have hInt := hPL (N.cluster u) (mem_clusters.mpr ⟨u, huV, rfl⟩)
      (N.cluster w) (mem_clusters.mpr ⟨w, hwV, rfl⟩)
      (N.cluster a) (mem_clusters.mpr ⟨a, haV, rfl⟩) hov_uw hov_ua
    have haOv : InOverlapClass N h a :=
      ⟨haV, u, huV, setsOverlap_comm.mp hov_ua,
        (inter_comm (N.cluster a) (N.cluster u)).trans (hInt.symm.trans hEq_uw)⟩
    exact haNot ⟨haV, a, haOv, N.anc_refl haV⟩
  rcases hbZone with ⟨_, v₀, hv₀Ov, hbv₀⟩
  rcases N.cluster_nonempty hbV with ⟨xb, hxb⟩
  have hv₀_sub_a : N.cluster v₀ ⊆ N.cluster a :=
    hSub_of_inter v₀ hv₀Ov ⟨xb, mem_inter.mpr
      ⟨N.cluster_mono hbv₀ hxb, N.cluster_mono (N.anc_of_mem_E hab) hxb⟩⟩
  have hh_sub_a : N.cluster h ⊆ N.cluster a :=
    (N.cluster_mono (strictAnc_of_inOverlapClass hreg hhV hv₀Ov).1).trans hv₀_sub_a
  rcases N.cluster_nonempty hhV with ⟨xh, hxh⟩
  have hAll_sub_a : ∀ u, InOverlapClass N h u → N.cluster u ⊆ N.cluster a := fun u huOv ↦
    hSub_of_inter u huOv ⟨xh, mem_inter.mpr
      ⟨N.cluster_mono (strictAnc_of_inOverlapClass hreg hhV huOv).1 hxh, hh_sub_a hxh⟩⟩
  have hrh_a : N.Anc r_h a := hrhMin a haV hAll_sub_a
  have hb_rh : N.StrictAnc b r_h :=
    ⟨N.anc_trans hbv₀ (hAnc_v v₀ hv₀Ov), fun heq ↦ hrhNot (heq ▸ ⟨hbV, v₀, hv₀Ov, hbv₀⟩)⟩
  by_contra hne_ar
  exact hreg.isShortcutFree a b ⟨hab, r_h, hrhV, hb_rh, ⟨hrh_a, Ne.symm hne_ar⟩⟩

private lemma not_strictAnc_of_inZone [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hCl : IsClosedClusterFamily N.leaves N.clusters)
    (hPL : HasPropertyL N.clusters)
    {h₁ h₂ : V} (hHyb₁ : N.IsHybrid h₁) (hHyb₂ : N.IsHybrid h₂)
    (hz₁₂ : InZone N h₁ h₂) (hstr : N.StrictAnc h₁ h₂) :
    False := by
  rcases hz₁₂ with ⟨_, v₁, ⟨hv₁V, w₁, hw₁V, hov₁, hEq₁⟩, hh₂v₁⟩
  have hh₁_sub_h₂ : N.cluster h₁ ⊆ N.cluster h₂ := N.cluster_mono hstr.1
  have hh₁_sub_w₁ : N.cluster h₁ ⊆ N.cluster w₁ := hEq₁ ▸ inter_subset_right
  have hh₂_w₁_eq : N.cluster h₂ ∩ N.cluster w₁ = N.cluster h₁ :=
    Subset.antisymm
      ((inter_subset_inter (N.cluster_mono hh₂v₁) Subset.rfl).trans (hEq₁ ▸ Subset.rfl))
      (subset_inter hh₁_sub_h₂ hh₁_sub_w₁)
  rcases N.cluster_nonempty hHyb₁.1 with ⟨xh, hxh⟩
  have hov_h₂w₁ : SetsOverlap (N.cluster h₂) (N.cluster w₁) := by
    rw [setsOverlap_iff]
    refine ⟨⟨xh, hh₂_w₁_eq ▸ hxh⟩, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · have hEqC : N.cluster h₂ = N.cluster h₁ :=
        (inter_eq_left.mpr hsub).symm.trans hh₂_w₁_eq
      exact hstr.2 (hreg.1 h₁ hHyb₁.1 h₂ hHyb₂.1 hEqC.symm)
    · exact (setsOverlap_iff.mp hov₁).2.2 (hsub.trans (N.cluster_mono hh₂v₁))
  obtain ⟨p₂, hp₂_in⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) hHyb₂.2)
  have hp₂h₂ : (p₂, h₂) ∈ N.E := mem_inNeighbors.mp hp₂_in
  obtain ⟨q₂, hq₂V, _, hq₂h₂, hov_pq₂, hEq_pq₂, _⟩ :=
    parent_inOverlapClass_of_isHybrid hreg hCl hHyb₂ hp₂h₂
  have hp₂V : p₂ ∈ N.V := N.fst_mem_V hp₂h₂
  have hw₁_sub_par : ∀ u ∈ N.V, ∀ z ∈ N.V, SetsOverlap (N.cluster u) (N.cluster z) →
      N.cluster u ∩ N.cluster z = N.cluster h₂ → N.cluster h₂ ⊆ N.cluster u →
      N.cluster w₁ ⊆ N.cluster u := by
    intro u huV z hzV hov_uz hEq_uz hh₂_u
    have hne : (N.cluster u ∩ N.cluster w₁).Nonempty :=
      ⟨xh, mem_inter.mpr ⟨(hh₁_sub_h₂.trans hh₂_u) hxh, hh₁_sub_w₁ hxh⟩⟩
    have hnot_uw₁ : ¬ N.cluster u ⊆ N.cluster w₁ := fun huw₁ ↦
      (setsOverlap_iff.mp hov_h₂w₁).2.1 (hh₂_u.trans huw₁)
    by_contra hnot_w₁u
    have hov_uw₁ : SetsOverlap (N.cluster u) (N.cluster w₁) :=
      setsOverlap_iff.mpr ⟨hne, hnot_uw₁, hnot_w₁u⟩
    have hInt := hPL (N.cluster u) (mem_clusters.mpr ⟨u, huV, rfl⟩)
      (N.cluster z) (mem_clusters.mpr ⟨z, hzV, rfl⟩)
      (N.cluster w₁) (mem_clusters.mpr ⟨w₁, hw₁V, rfl⟩) hov_uz hov_uw₁
    have hh₂_eq : N.cluster u ∩ N.cluster w₁ = N.cluster h₂ := hInt.symm.trans hEq_uz
    exact (setsOverlap_iff.mp hov_h₂w₁).2.1 (hh₂_eq ▸ inter_subset_right)
  have hw₁_p₂ := hw₁_sub_par p₂ hp₂V q₂ hq₂V hov_pq₂ hEq_pq₂
    (N.cluster_mono (N.anc_of_mem_E hp₂h₂))
  have hw₁_q₂ := hw₁_sub_par q₂ hq₂V p₂ hp₂V (setsOverlap_comm.mp hov_pq₂)
    ((inter_comm _ _).trans hEq_pq₂) (N.cluster_mono (N.anc_of_mem_E hq₂h₂))
  have hw₁_h₂ : N.cluster w₁ ⊆ N.cluster h₂ := hEq_pq₂ ▸ subset_inter hw₁_p₂ hw₁_q₂
  exact (setsOverlap_iff.mp hov_h₂w₁).2.2 hw₁_h₂

/-- Any regular DAG whose clustering system is closed and satisfies property `(L)` is a
level-1 network (`\cite[Prop~18]{Hellmuth2023}`). -/
theorem IsRegular.isLevelOne_of_isClosedClusterFamily_of_hasPropertyL [DecidableEq V] {N : DAG V}
    (hreg : N.IsRegular) (hCl : IsClosedClusterFamily N.leaves N.clusters)
    (hPL : HasPropertyL N.clusters) :
    N.IsLevelOne := by
  refine ⟨hreg.isNetwork_iff_leaves_mem_clusters.mpr hCl.1.2.2.2,
    fun B hB r hr h₁ hh₁_er h₂ hh₂_er hHyb₁ hHyb₂ ↦ ?_⟩
  have hInZone_of_mem : ∀ {ha hb : V}, ha ∈ B.erase r → hb ∈ B.erase r →
      N.IsHybrid ha → InZone N ha hb := by
    intro ha hb hha_er hhb_er hHyb_a
    obtain ⟨r_a, hraV, hAnc_a, hMin_a, hraNot⟩ := exists_zone_apex hreg hCl hHyb_a
    have hhaZone : InZone N ha ha := inZone_hybrid_self hreg hCl hHyb_a
    have hha_ne_ra : ha ≠ r_a := fun heq ↦ hraNot (heq ▸ hhaZone)
    have hha_er_ra : ha ∈ B.erase r_a := mem_erase.mpr ⟨hha_ne_ra, (mem_erase.mp hha_er).2⟩
    have hConn_er : N.IsUndirectedConnected (B.erase r_a) := by
      by_cases hraB : r_a ∈ B
      · exact hB.1.2 r_a hraB ⟨ha, hha_er_ra⟩
      · rw [erase_eq_of_notMem hraB]
        exact hB.1.1
    have hAll_er : ∀ x ∈ B.erase r_a, InZone N ha x := by
      intro x hx_er
      have hpath := hConn_er.2.2 ha hha_er_ra x hx_er
      change ReflTransGen (N.UndirStep (B.erase r_a)) ha x at hpath
      induction hpath with
      | refl => exact hhaZone
      | @tail y z _ hyz ih =>
        have hyZone := ih hyz.1
        have hz_ne_ra : z ≠ r_a := (mem_erase.mp hyz.2.1).1
        rcases hyz.2.2 with he_yz | he_zy
        · rcases hyZone with ⟨_, v, hvOv, hyv⟩
          exact ⟨N.snd_mem_V he_yz, v, hvOv, N.anc_trans (N.anc_of_mem_E he_yz) hyv⟩
        · by_contra hzNot
          exact hz_ne_ra (zone_cut_eq_apex hreg hPL hHyb_a.1 hraV hAnc_a hMin_a hraNot
            he_zy hzNot hyZone)
    have hhb_ne_ra : hb ≠ r_a := by
      intro hEq
      have hraB : r_a ∈ B := hEq ▸ (mem_erase.mp hhb_er).2
      have hra_ne_r : r_a ≠ r := hEq ▸ (mem_erase.mp hhb_er).1
      have hrZone : InZone N ha r :=
        hAll_er r (mem_erase.mpr ⟨Ne.symm hra_ne_r, hr.1⟩)
      rcases hrZone with ⟨_, v, hvOv, hrv⟩
      have hr_ra : N.Anc r r_a := N.anc_trans hrv (hAnc_a v hvOv)
      exact hra_ne_r (hr.2 r_a hraB hr_ra)
    exact hAll_er hb (mem_erase.mpr ⟨hhb_ne_ra, (mem_erase.mp hhb_er).2⟩)
  have hz₁₂ : InZone N h₁ h₂ := hInZone_of_mem hh₁_er hh₂_er hHyb₁
  have hz₂₁ : InZone N h₂ h₁ := hInZone_of_mem hh₂_er hh₁_er hHyb₂
  by_contra hne
  by_cases hh₁₂ : N.Anc h₁ h₂
  · exact not_strictAnc_of_inZone hreg hCl hPL hHyb₁ hHyb₂ hz₁₂ ⟨hh₁₂, hne⟩
  · by_cases hh₂₁ : N.Anc h₂ h₁
    · exact not_strictAnc_of_inZone hreg hCl hPL hHyb₂ hHyb₁ hz₂₁ ⟨hh₂₁, Ne.symm hne⟩
    · rcases hz₁₂ with ⟨_, v₁, hv₁Ov, hh₂v₁⟩
      rcases hz₂₁ with ⟨_, v₂, hv₂Ov, hh₁v₂⟩
      have hh₁v₁ : N.Anc h₁ v₁ := (strictAnc_of_inOverlapClass hreg hHyb₁.1 hv₁Ov).1
      have hh₂v₂ : N.Anc h₂ v₂ := (strictAnc_of_inOverlapClass hreg hHyb₂.1 hv₂Ov).1
      rcases N.cluster_nonempty hHyb₁.1 with ⟨xh₁, hxh₁⟩
      rcases N.cluster_nonempty hHyb₂.1 with ⟨xh₂, hxh₂⟩
      have hne_v₁₂ : (N.cluster v₁ ∩ N.cluster v₂).Nonempty :=
        ⟨xh₁, mem_inter.mpr ⟨N.cluster_mono hh₁v₁ hxh₁, N.cluster_mono hh₁v₂ hxh₁⟩⟩
      by_cases hsub₁₂ : N.cluster v₁ ⊆ N.cluster v₂
      · rcases hv₂Ov with ⟨hv₂V, w₂, hw₂V, hov₂, hEq₂⟩
        have hv₁w₂_eq : N.cluster v₁ ∩ N.cluster w₂ = N.cluster h₂ :=
          Subset.antisymm
            ((inter_subset_inter hsub₁₂ Subset.rfl).trans (hEq₂ ▸ Subset.rfl))
            (subset_inter (N.cluster_mono hh₂v₁) (hEq₂ ▸ inter_subset_right))
        have hov_v₁w₂ : SetsOverlap (N.cluster v₁) (N.cluster w₂) := by
          rw [setsOverlap_iff]
          refine ⟨⟨xh₂, hv₁w₂_eq ▸ hxh₂⟩, fun hsub ↦ ?_,
            fun hsub ↦ (setsOverlap_iff.mp hov₂).2.2 (hsub.trans hsub₁₂)⟩
          have hh₁_sub_h₂ : N.cluster h₁ ⊆ N.cluster h₂ :=
            (N.cluster_mono hh₁v₁).trans ((inter_eq_left.mpr hsub).symm.trans hv₁w₂_eq).subset
          exact hh₁₂ ((hreg.anc_iff_cluster_subset hHyb₁.1 hHyb₂.1).mpr hh₁_sub_h₂)
        exact hne (inOverlapClass_unique hreg hPL hHyb₁.1 hHyb₂.1 hv₁Ov
          ⟨hv₁Ov.1, w₂, hw₂V, hov_v₁w₂, hv₁w₂_eq⟩)
      · by_cases hsub₂₁ : N.cluster v₂ ⊆ N.cluster v₁
        · rcases hv₁Ov with ⟨hv₁V, w₁, hw₁V, hov₁, hEq₁⟩
          have hv₂w₁_eq : N.cluster v₂ ∩ N.cluster w₁ = N.cluster h₁ :=
            Subset.antisymm
              ((inter_subset_inter hsub₂₁ Subset.rfl).trans (hEq₁ ▸ Subset.rfl))
              (subset_inter (N.cluster_mono hh₁v₂) (hEq₁ ▸ inter_subset_right))
          have hov_v₂w₁ : SetsOverlap (N.cluster v₂) (N.cluster w₁) := by
            rw [setsOverlap_iff]
            refine ⟨⟨xh₁, hv₂w₁_eq ▸ hxh₁⟩, fun hsub ↦ ?_,
              fun hsub ↦ (setsOverlap_iff.mp hov₁).2.2 (hsub.trans hsub₂₁)⟩
            have hh₂_sub_h₁ : N.cluster h₂ ⊆ N.cluster h₁ :=
              (N.cluster_mono hh₂v₂).trans ((inter_eq_left.mpr hsub).symm.trans hv₂w₁_eq).subset
            exact hh₂₁ ((hreg.anc_iff_cluster_subset hHyb₂.1 hHyb₁.1).mpr hh₂_sub_h₁)
          exact hne (inOverlapClass_unique hreg hPL hHyb₁.1 hHyb₂.1
            ⟨hv₂Ov.1, w₁, hw₁V, hov_v₂w₁, hv₂w₁_eq⟩ hv₂Ov)
        · have hov_v₁₂ : SetsOverlap (N.cluster v₁) (N.cluster v₂) :=
            setsOverlap_iff.mpr ⟨hne_v₁₂, hsub₁₂, hsub₂₁⟩
          rcases hv₁Ov with ⟨hv₁V, w₁, hw₁V, hov₁, hEq₁⟩
          rcases hv₂Ov with ⟨hv₂V, w₂, hw₂V, hov₂, hEq₂⟩
          have hInt₁ := hPL (N.cluster v₁) (mem_clusters.mpr ⟨v₁, hv₁V, rfl⟩)
            (N.cluster w₁) (mem_clusters.mpr ⟨w₁, hw₁V, rfl⟩)
            (N.cluster v₂) (mem_clusters.mpr ⟨v₂, hv₂V, rfl⟩) hov₁ hov_v₁₂
          have hInt₂ := hPL (N.cluster v₂) (mem_clusters.mpr ⟨v₂, hv₂V, rfl⟩)
            (N.cluster w₂) (mem_clusters.mpr ⟨w₂, hw₂V, rfl⟩)
            (N.cluster v₁) (mem_clusters.mpr ⟨v₁, hv₁V, rfl⟩) hov₂
            (setsOverlap_comm.mp hov_v₁₂)
          have hC_eq : N.cluster h₁ = N.cluster h₂ :=
            hEq₁.symm.trans (hInt₁.trans ((inter_comm _ _).trans (hInt₂.symm.trans hEq₂)))
          exact hne (hreg.1 h₁ hHyb₁.1 h₂ hHyb₂.1 hC_eq)

/-- For every DAG $G$, the following statements are equivalent:
(1) $\mathrm{Reg}_2(G)$ is a phylogenetic level-1 network;
(2) $\mathscr{G}_{\trianglelefteq_G}$ is a phylogenetic level-1 network;
(3) $\mathfrak{C}^{\mathfrak{lca}_2}(G)$ is closed and satisfies property `(L)`. -/
theorem canon_lvl1_tfae [Infinite V] [DecidableEq V] (G : DAG V) :
    List.TFAE [
      G.reg₂.IsPhylogenetic ∧ G.reg₂.IsLevelOne,
      (canonicalDAG G.lcaRel).IsPhylogenetic ∧ (canonicalDAG G.lcaRel).IsLevelOne,
      IsClosedClusterFamily G.leaves G.lca2Clusters ∧ HasPropertyL G.lca2Clusters
    ] := by
  tfae_have 1 ↔ 2 :=
    and_congr G.reg₂_iso_canonicalDAG_lcaRel.isPhylogenetic_iff
      G.reg₂_iso_canonicalDAG_lcaRel.isLevelOne_iff
  tfae_have 1 → 3 := fun ⟨_, hL1⟩ ↦ by
    have hCl := hL1.isClosedClusterFamily
    have hPL := hL1.hasPropertyL
    rw [G.reg₂_leaves, G.reg₂_clusters] at hCl
    rw [G.reg₂_clusters] at hPL
    exact ⟨hCl, hPL⟩
  tfae_have 3 → 1 := fun ⟨hCl, hPL⟩ ↦ by
    have hCl' : IsClosedClusterFamily G.reg₂.leaves G.reg₂.clusters := by
      rwa [G.reg₂_leaves, G.reg₂_clusters]
    have hPL' : HasPropertyL G.reg₂.clusters := by
      rwa [G.reg₂_clusters]
    exact ⟨G.reg₂_isPhylogenetic,
      G.reg₂_isRegular.isLevelOne_of_isClosedClusterFamily_of_hasPropertyL hCl' hPL'⟩
  tfae_finish

/-- Without `[Infinite V]`, `sumCanonicalDAG G.lcaRel` satisfies the full 3-way equivalence of
`\label{cor:canon-lvl1}`. -/
theorem canon_lvl1_sumCanonicalDAG_tfae [DecidableEq V] (G : DAG V) :
    List.TFAE [
      G.reg₂.IsPhylogenetic ∧ G.reg₂.IsLevelOne,
      (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).IsPhylogenetic ∧
        (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).IsLevelOne,
      IsClosedClusterFamily G.leaves G.lca2Clusters ∧ HasPropertyL G.lca2Clusters
    ] := by
  tfae_have 1 ↔ 2 :=
    and_congr G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel.isPhylogenetic_iff
      G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel.isLevelOne_iff
  tfae_have 1 → 3 := fun ⟨_, hL1⟩ ↦ by
    have hCl := hL1.isClosedClusterFamily
    have hPL := hL1.hasPropertyL
    rw [G.reg₂_leaves, G.reg₂_clusters] at hCl
    rw [G.reg₂_clusters] at hPL
    exact ⟨hCl, hPL⟩
  tfae_have 3 → 1 := fun ⟨hCl, hPL⟩ ↦ by
    have hCl' : IsClosedClusterFamily G.reg₂.leaves G.reg₂.clusters := by
      rwa [G.reg₂_leaves, G.reg₂_clusters]
    have hPL' : HasPropertyL G.reg₂.clusters := by
      rwa [G.reg₂_clusters]
    exact ⟨G.reg₂_isPhylogenetic,
      G.reg₂_isRegular.isLevelOne_of_isClosedClusterFamily_of_hasPropertyL hCl' hPL'⟩
  tfae_finish

/-! ### 2. The General Encoding Principle -/

/-- Two DAGs on `V` that are both `LeafMapIso` to a common target `K : DAG W` along an
injective leaf map `ι : V → W` are leaf-fixing isomorphic (`G.Iso H`). -/
theorem LeafMapIso.toIso_of_injective {W : Type*} {G H : DAG V} {K : DAG W} {ι : V → W}
    (hι : Function.Injective ι) (hGK : G.LeafMapIso K ι) (hHK : H.LeafMapIso K ι) :
    G.Iso H := by
  rcases hGK with ⟨hLK1, φ₁, hadj₁, hfix₁⟩
  rcases hHK with ⟨hLK2, φ₂, hadj₂, hfix₂⟩
  have hleaves : G.leaves = H.leaves := by
    ext x
    constructor <;> intro hx
    · rcases (hLK2 (ι x)).mp ((hLK1 (ι x)).mpr ⟨x, hx, rfl⟩) with ⟨x', hx', hxx'⟩
      exact hι hxx' ▸ hx'
    · rcases (hLK1 (ι x)).mp ((hLK2 (ι x)).mpr ⟨x, hx, rfl⟩) with ⟨x', hx', hxx'⟩
      exact hι hxx' ▸ hx'
  refine ⟨hleaves, φ₁.trans φ₂.symm, fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Equiv.trans_apply]
    have h1 := hadj₁ u v
    have h2 := hadj₂ (φ₂.symm (φ₁ u)) (φ₂.symm (φ₁ v))
    simp only [Equiv.apply_symm_apply] at h2
    exact h1.trans h2.symm
  · simp only [Equiv.trans_apply]
    have hxH : x.1 ∈ H.leaves := hleaves ▸ hx
    have h1 : (φ₁ x).1 = ι x.1 := hfix₁ x hx
    have h2 : (φ₂ ⟨x.1, H.leaves_subset_V hxH⟩).1 = ι x.1 := hfix₂ ⟨x.1, H.leaves_subset_V hxH⟩ hxH
    have hφ_eq : φ₁ x = φ₂ ⟨x.1, H.leaves_subset_V hxH⟩ := Subtype.ext (h1.trans h2.symm)
    have hsymm := (congrArg φ₂.symm hφ_eq).trans (φ₂.symm_apply_apply ⟨x.1, H.leaves_subset_V hxH⟩)
    exact congrArg Subtype.val hsymm

/-- If $G \simeq H$, then $\trianglelefteq_G = \trianglelefteq_H$; moreover, if
$\trianglelefteq_G = \trianglelefteq_H$, then $\mathrm{Reg}_2(G) \simeq \mathrm{Reg}_2(H)$. -/
theorem lcaRel_eq_and_reg₂_iso (G H : DAG V) :
    (G.Iso H → G.lcaRel = H.lcaRel) ∧
      (G.lcaRel = H.lcaRel → G.reg₂.Iso H.reg₂) := by
  refine ⟨fun h ↦ h.lcaRel_eq, fun hrel ↦ ?_⟩
  have hG := G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel
  have hH := H.reg₂_leafMapIso_sumCanonicalDAG_lcaRel
  have hK : sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty =
      sumCanonicalDAG H.lcaRel H.relQuotient_lcaRel_nonempty := by
    simp only [hrel]
  rw [hK] at hG
  exact LeafMapIso.toIso_of_injective Sum.inl_injective hG hH

end DAG

/-- If $\mathrm{Reg}_2(G) \simeq \mathrm{Reg}_2(H) \implies G \simeq H$ holds for all
$G, H \in \mathcal{C}$, then $\mathcal{C}$ is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_of_reg₂_iso_imp_iso {C : Set (DAG V)}
    (h : ∀ G ∈ C, ∀ H ∈ C, G.reg₂.Iso H.reg₂ → G.Iso H) :
    IsEncodedByRel C := fun G hG H hH ↦
  ⟨fun hiso ↦ hiso.lcaRel_eq,
   fun hrel ↦ h G hG H hH ((DAG.lcaRel_eq_and_reg₂_iso G H).2 hrel)⟩

/-- If $\mathrm{Reg}_2(G) \simeq G$ holds for every $G \in \mathcal{C}$, then $\mathcal{C}$ is
encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_of_reg₂_iso_self {C : Set (DAG V)}
    (h : ∀ G ∈ C, G.reg₂.Iso G) :
    IsEncodedByRel C :=
  isEncodedByRel_of_reg₂_iso_imp_iso fun G hG H hH hreg ↦
    (h G hG).symm.trans (hreg.trans (h H hH))

/-- The class of shortcut-free and 2-lca-relevant DAGs is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_shortcutFree_twoLCARelevant :
    IsEncodedByRel {G : DAG V | G.IsShortcutFree ∧ G.IsTwoLCARelevant} :=
  isEncodedByRel_of_reg₂_iso_self fun G ⟨hSF, h2⟩ ↦ by
    have heq : G.reg₂ = G :=
      ((G.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2, hSF⟩).symm
    rw [heq]
    exact DAG.Iso.refl G

namespace DAG

/-! ### 3. Phylogenetic Trees and Regular Level-1 Networks -/

/-- In a tree-child DAG $N$, every vertex $u \in V(N)$ has a leaf descendant
$x \in \mathrm{leaves}(N)$ reached along tree-edges such that
$x \in \mathtt{C}_N(v) \implies u \preceq_N v \lor v \preceq_N u$ for every $v \in V(N)$. -/
theorem IsTreeChild.exists_tree_leaf {N : DAG V} (hTC : N.IsTreeChild) {u : V} (huV : u ∈ N.V) :
    ∃ x ∈ N.leaves, N.Anc x u ∧ ∀ v ∈ N.V, x ∈ N.cluster v → N.Anc u v ∨ N.Anc v u := by
  classical
  have hInd : ∀ n : ℕ, ∀ w ∈ N.V,
      (N.V.filter (fun z ↦ N.StrictAnc z w)).card ≤ n →
      ∃ x ∈ N.leaves, N.Anc x w ∧ ∀ v ∈ N.V, x ∈ N.cluster v → N.Anc w v ∨ N.Anc v w := by
    intro n
    induction n with
    | zero =>
      intro w hwV hcard
      have hwL : w ∈ N.leaves := by
        rw [N.isLeaf_iff_forall_anc_eq hwV]
        intro z hzw
        by_contra hne
        have hz_in : z ∈ N.V.filter (fun a ↦ N.StrictAnc a w) :=
          mem_filter.mpr ⟨hzw.1, hzw, hne⟩
        have hpos : 0 < (N.V.filter (fun a ↦ N.StrictAnc a w)).card := card_pos.mpr ⟨z, hz_in⟩
        omega
      refine ⟨w, hwL, N.anc_refl hwV, fun v _ hxv ↦ Or.inl (mem_cluster.mp hxv).2⟩
    | succ n ih =>
      intro w hwV hcard
      by_cases hwL : w ∈ N.leaves
      · refine ⟨w, hwL, N.anc_refl hwV, fun v _ hxv ↦ Or.inl (mem_cluster.mp hxv).2⟩
      · obtain ⟨c, hwc, hcind⟩ := hTC w hwV hwL
        have hcV : c ∈ N.V := N.snd_mem_V hwc
        have hstr_cw : N.StrictAnc c w := N.strictAnc_of_mem_E hwc
        have hssub : N.V.filter (fun z ↦ N.StrictAnc z c) ⊂
            N.V.filter (fun z ↦ N.StrictAnc z w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
          · rcases mem_filter.mp hz with ⟨hzV, hzc⟩
            exact mem_filter.mpr ⟨hzV, N.strictAnc_trans hzc hstr_cw⟩
          · have hc_in : c ∈ N.V.filter (fun z ↦ N.StrictAnc z c) :=
              heq ▸ mem_filter.mpr ⟨hcV, hstr_cw⟩
            exact N.strictAnc_irrefl c (mem_filter.mp hc_in).2
        have hle : (N.V.filter (fun z ↦ N.StrictAnc z c)).card ≤ n :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hssub) hcard)
        obtain ⟨x, hxL, hxc, hprop⟩ := ih c hcV hle
        refine ⟨x, hxL, N.anc_trans hxc hstr_cw.1, fun v hvV hxv ↦ ?_⟩
        rcases hprop v hvV hxv with hcv | hvc
        · by_cases hcv_eq : c = v
          · exact Or.inr (hcv_eq ▸ hstr_cw.1)
          · rcases ReflTransGen.cases_tail hcv.2.2 with rfl | ⟨p, hpv, hpc⟩
            · exact (hcv_eq rfl).elim
            · have htree : N.TreeEdge w c := ⟨hwc, hcind⟩
              rw [TreeEdge.parent_eq htree hpc] at hpv
              exact Or.inl ⟨hwV, hvV, hpv⟩
        · exact Or.inr (N.anc_trans hvc hstr_cw.1)
  exact hInd (N.V.filter (fun z ↦ N.StrictAnc z u)).card u huV le_rfl

/-- Every strong-phylogenetic, shortcut-free, tree-child DAG is regular. -/
theorem isRegular_of_isStrongPhylogenetic_isShortcutFree_isTreeChild {N : DAG V}
    (hSP : N.IsStrongPhylogenetic) (hSF : N.IsShortcutFree) (hTC : N.IsTreeChild) :
    N.IsRegular := by
  classical
  have hAncC : ∀ u ∈ N.V, ∀ v ∈ N.V, N.Anc u v ↔ N.cluster u ⊆ N.cluster v := by
    intro u huV v hvV
    refine ⟨N.cluster_mono, fun hsub ↦ ?_⟩
    by_contra hnot
    obtain ⟨xu, hxuL, hxu_anc, hxu_prop⟩ := hTC.exists_tree_leaf huV
    have hxu_mem : xu ∈ N.cluster v := hsub (mem_cluster.mpr ⟨hxuL, hxu_anc⟩)
    rcases hxu_prop v hvV hxu_mem with huv | hvu
    · exact hnot huv
    · have hstr_vu : N.StrictAnc v u := ⟨hvu, fun heq ↦ hnot (heq ▸ N.anc_refl hvV)⟩
      rcases strictAnc_iff_transGen.mp hstr_vu with ⟨_, _, htr⟩
      rcases TransGen.head'_iff.mp htr with ⟨w, huw, hvw⟩
      have hwV : w ∈ N.V := N.snd_mem_V huw
      have hCw_eq : N.cluster w = N.cluster u :=
        Subset.antisymm (N.cluster_mono (N.anc_of_mem_E huw))
          (hsub.trans (N.cluster_mono ⟨hvV, hwV, hvw⟩))
      have hout_pos : 0 < N.outdeg u := card_pos.mpr ⟨w, mem_outNeighbors.mpr huw⟩
      have hout_ne1 : N.outdeg u ≠ 1 := hSP u huV
      have hpos₂ : 0 < ((N.outNeighbors u).erase w).card := by
        rw [card_erase_of_mem (mem_outNeighbors.mpr huw)]
        change 0 < N.outdeg u - 1
        omega
      obtain ⟨w', hw'_er⟩ := card_pos.mp hpos₂
      rcases mem_erase.mp hw'_er with ⟨hw'_ne, hw'_out⟩
      have huw' : (u, w') ∈ N.E := mem_outNeighbors.mp hw'_out
      have hw'V : w' ∈ N.V := N.snd_mem_V huw'
      obtain ⟨xw', hxw'L, hxw'_anc, hxw'_prop⟩ := hTC.exists_tree_leaf hw'V
      have hxw'_mem : xw' ∈ N.cluster w := by
        rw [hCw_eq]
        exact mem_cluster.mpr ⟨hxw'L, N.anc_trans hxw'_anc (N.anc_of_mem_E huw')⟩
      rcases hxw'_prop w hwV hxw'_mem with hw'w | hww'
      · exact hSF u w' ⟨huw', w, hwV, ⟨hw'w, hw'_ne⟩, N.strictAnc_of_mem_E huw⟩
      · exact hSF u w ⟨huw, w', hw'V, ⟨hww', Ne.symm hw'_ne⟩, N.strictAnc_of_mem_E huw'⟩
  have hinj : ∀ u ∈ N.V, ∀ v ∈ N.V, N.cluster u = N.cluster v → u = v := fun u huV v hvV hC ↦
    N.anc_antisymm ((hAncC u huV v hvV).mpr (hC ▸ Subset.rfl))
      ((hAncC v hvV u huV).mpr (hC ▸ Subset.rfl))
  refine ⟨hinj, fun u huV v hvV ↦ ?_⟩
  refine ⟨fun huv ↦ ?_, fun harc ↦ ?_⟩
  · rw [mem_subsetHasseArcs]
    have hstr : N.StrictAnc v u := N.strictAnc_of_mem_E huv
    have hssub : N.cluster v ⊂ N.cluster u :=
      ssubset_of_subset_of_ne (N.cluster_mono hstr.1) (fun hC ↦ hstr.2 (hinj v hvV u huV hC))
    refine ⟨mem_clusters.mpr ⟨u, huV, rfl⟩, mem_clusters.mpr ⟨v, hvV, rfl⟩, hssub, ?_⟩
    intro D hDC hvD hDu
    rcases mem_clusters.mp hDC with ⟨z, hzV, rfl⟩
    have hvz : N.Anc v z := (hAncC v hvV z hzV).mpr hvD
    have hzu : N.Anc z u := (hAncC z hzV u huV).mpr hDu
    by_cases hzv : z = v
    · exact Or.inr (hzv ▸ rfl)
    · by_cases hzu' : z = u
      · exact Or.inl (hzu' ▸ rfl)
      · exact (hSF u v ⟨huv, z, hzV, ⟨hvz, Ne.symm hzv⟩, ⟨hzu, hzu'⟩⟩).elim
  · rcases mem_subsetHasseArcs.mp harc with ⟨_, _, hssub, hmin⟩
    have hstr : N.StrictAnc v u := ⟨(hAncC v hvV u huV).mpr hssub.subset,
      fun hvu ↦ hssub.ne (congrArg N.cluster hvu)⟩
    rcases strictAnc_iff_transGen.mp hstr with ⟨_, _, htr⟩
    rcases TransGen.head'_iff.mp htr with ⟨z, huz, hzv⟩
    have hzV : z ∈ N.V := N.snd_mem_V huz
    rcases hmin (N.cluster z) (mem_clusters.mpr ⟨z, hzV, rfl⟩)
      (N.cluster_mono ⟨hvV, hzV, hzv⟩) (N.cluster_mono (N.anc_of_mem_E huz)) with hzuC | hzvC
    · exact ((N.strictAnc_of_mem_E huz).2 (hinj z hzV u huV hzuC)).elim
    · rwa [hinj z hzV v hvV hzvC] at huz

/-- A level-1 network is regular if and only if it is strong-phylogenetic and shortcut-free
(`\cite[Prop~15]{Hellmuth2023}`). -/
theorem isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne
    [DecidableEq V] {N : DAG V} :
    (N.IsRegular ∧ N.IsLevelOne) ↔
      (N.IsStrongPhylogenetic ∧ N.IsShortcutFree ∧ N.IsLevelOne) := by
  refine ⟨fun ⟨hreg, hL1⟩ ↦ ⟨hreg.isStrongPhylogenetic, hreg.isShortcutFree, hL1⟩,
    fun ⟨hSP, hSF, hL1⟩ ↦ ⟨?_, hL1⟩⟩
  exact isRegular_of_isStrongPhylogenetic_isShortcutFree_isTreeChild hSP hSF
    (hL1.isTreeChild_of_isPhylogenetic hSP.isPhylogenetic)

/-- Every rooted tree is shortcut-free. -/
theorem IsTree.isShortcutFree {T : DAG V} (hT : T.IsTree) : T.IsShortcutFree := by
  classical
  intro u w ⟨huw, z, hzV, hwz, hzu⟩
  rcases strictAnc_iff_transGen.mp hwz with ⟨_, _, htr⟩
  rcases TransGen.tail'_iff.mp htr with ⟨p, hzp, hpw⟩
  have hup : u ≠ p := fun hup_eq ↦
    hzu.2 (T.anc_antisymm hzu.1 ⟨T.fst_mem_V huw, hzV, hup_eq ▸ hzp⟩)
  have hwV : w ∈ T.V := T.snd_mem_V huw
  have hsub : ({u, p} : Finset V) ⊆ T.inNeighbors w := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact mem_inNeighbors.mpr huw
    · exact mem_singleton.mp ha' ▸ mem_inNeighbors.mpr hpw
  exact hT.2 w hwV ⟨hwV, (card_pair hup).symm.le.trans (card_le_card hsub)⟩

/-- Every phylogenetic tree is 2-lca-relevant (`\cite[Cor~7.10]{HL:24}`). -/
theorem IsTree.isTwoLCARelevant_of_isPhylogenetic {T : DAG V}
    (hT : T.IsTree) (hP : T.IsPhylogenetic) :
    T.IsTwoLCARelevant := by
  classical
  intro v hvV
  by_cases hvL : v ∈ T.leaves
  · exact ⟨v, hvL, v, hvL, T.isUniqueLCA_self hvV⟩
  · have hout_pos : 0 < T.outdeg v := by
      by_contra h0
      exact hvL (mem_leaves.mpr ⟨hvV, Nat.eq_zero_of_not_pos h0⟩)
    have hin_le1 : T.indeg v ≤ 1 := by
      by_contra h2
      exact hT.2 v hvV ⟨hvV, by omega⟩
    have hout_ne1 : T.outdeg v ≠ 1 := fun h1 ↦ hP v hvV ⟨h1, hin_le1⟩
    obtain ⟨c₁, hc₁_out⟩ := card_pos.mp hout_pos
    have hvc₁ : (v, c₁) ∈ T.E := mem_outNeighbors.mp hc₁_out
    have hpos₂ : 0 < ((T.outNeighbors v).erase c₁).card := by
      rw [card_erase_of_mem hc₁_out]
      change 0 < T.outdeg v - 1
      omega
    obtain ⟨c₂, hc₂_er⟩ := card_pos.mp hpos₂
    rcases mem_erase.mp hc₂_er with ⟨hc₂_ne, hc₂_out⟩
    have hvc₂ : (v, c₂) ∈ T.E := mem_outNeighbors.mp hc₂_out
    rcases T.cluster_nonempty (T.snd_mem_V hvc₁) with ⟨x, hxC⟩
    rcases T.cluster_nonempty (T.snd_mem_V hvc₂) with ⟨y, hyC⟩
    rcases mem_cluster.mp hxC with ⟨hxL, hxc₁⟩
    rcases mem_cluster.mp hyC with ⟨hyL, hyc₂⟩
    refine ⟨x, hxL, y, hyL, ?_⟩
    rw [isUniqueLCA_iff_least]
    refine ⟨⟨T.anc_trans hxc₁ (T.anc_of_mem_E hvc₁), T.anc_trans hyc₂ (T.anc_of_mem_E hvc₂)⟩,
      fun u ⟨hxu, hyu⟩ ↦ ?_⟩
    rcases hT.anc_comparable_of_anc hxu (T.anc_trans hxc₁ (T.anc_of_mem_E hvc₁)) with huv | hvu
    · by_cases huv_eq : u = v
      · rw [huv_eq]
        exact T.anc_refl hvV
      · exfalso
        have hstr_uv : T.StrictAnc u v := ⟨huv, huv_eq⟩
        have hstep_c₁ : T.Anc u c₁ := by
          rcases ReflTransGen.cases_tail hxu.2.2 with rfl | ⟨p, hpu, hpx⟩
          · have hyx : y = x := T.anc_leaf_eq hxL hyu
            rcases hT.anc_comparable_of_anc hxc₁ (hyx ▸ hyc₂) with hc₁₂ | hc₂₁
            · exact (hT.isShortcutFree v c₁
                ⟨hvc₁, c₂, T.snd_mem_V hvc₂, ⟨hc₁₂, hc₂_ne.symm⟩, T.strictAnc_of_mem_E hvc₂⟩).elim
            · exact (hT.isShortcutFree v c₂
                ⟨hvc₂, c₁, T.snd_mem_V hvc₁, ⟨hc₂₁, hc₂_ne⟩, T.strictAnc_of_mem_E hvc₁⟩).elim
          · rcases ReflTransGen.cases_tail hxc₁.2.2 with rfl | ⟨q, hqc₁, hqx⟩
            · have hp_eq : p = v := by
                by_contra hpv
                have hsub : ({p, v} : Finset V) ⊆ T.inNeighbors x := by
                  intro z hz
                  rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inNeighbors.mpr hpx
                  · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hvc₁
                exact hT.2 x hxu.1 ⟨hxu.1, (card_pair hpv).symm.le.trans (card_le_card hsub)⟩
              subst hp_eq
              exact (hstr_uv.2 (T.anc_antisymm huv ⟨hvV, hxu.2.1, hpu⟩)).elim
            · have hp_eq : p = q := by
                by_contra hpq
                have hsub : ({p, q} : Finset V) ⊆ T.inNeighbors x := by
                  intro z hz
                  rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inNeighbors.mpr hpx
                  · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hqx
                exact hT.2 x hxu.1 ⟨hxu.1, (card_pair hpq).symm.le.trans (card_le_card hsub)⟩
              subst hp_eq
              rcases hT.anc_comparable_of_anc ⟨T.fst_mem_V hpx, hxu.2.1, hpu⟩
                  ⟨T.fst_mem_V hpx, T.snd_mem_V hvc₁, hqc₁⟩ with huc₁ | hc₁u
              · exact huc₁
              · by_cases huc₁_eq : u = c₁
                · exact huc₁_eq.symm ▸ T.anc_refl (T.snd_mem_V hvc₁)
                · exact (hT.isShortcutFree v c₁
                    ⟨hvc₁, u, hxu.2.1, ⟨hc₁u, Ne.symm huc₁_eq⟩, hstr_uv⟩).elim
        have hstep_c₂ : T.Anc u c₂ := by
          rcases ReflTransGen.cases_tail hyu.2.2 with rfl | ⟨p, hpu, hpy⟩
          · have hxy : x = y := T.anc_leaf_eq hyL hxu
            rcases hT.anc_comparable_of_anc (hxy ▸ hxc₁) hyc₂ with hc₁₂ | hc₂₁
            · exact (hT.isShortcutFree v c₁
                ⟨hvc₁, c₂, T.snd_mem_V hvc₂, ⟨hc₁₂, hc₂_ne.symm⟩, T.strictAnc_of_mem_E hvc₂⟩).elim
            · exact (hT.isShortcutFree v c₂
                ⟨hvc₂, c₁, T.snd_mem_V hvc₁, ⟨hc₂₁, hc₂_ne⟩, T.strictAnc_of_mem_E hvc₁⟩).elim
          · rcases ReflTransGen.cases_tail hyc₂.2.2 with rfl | ⟨q, hqc₂, hqy⟩
            · have hp_eq : p = v := by
                by_contra hpv
                have hsub : ({p, v} : Finset V) ⊆ T.inNeighbors y := by
                  intro z hz
                  rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inNeighbors.mpr hpy
                  · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hvc₂
                exact hT.2 y hyu.1 ⟨hyu.1, (card_pair hpv).symm.le.trans (card_le_card hsub)⟩
              subst hp_eq
              exact (hstr_uv.2 (T.anc_antisymm huv ⟨hvV, hyu.2.1, hpu⟩)).elim
            · have hp_eq : p = q := by
                by_contra hpq
                have hsub : ({p, q} : Finset V) ⊆ T.inNeighbors y := by
                  intro z hz
                  rcases mem_insert.mp hz with rfl | hz'
                  · exact mem_inNeighbors.mpr hpy
                  · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hqy
                exact hT.2 y hyu.1 ⟨hyu.1, (card_pair hpq).symm.le.trans (card_le_card hsub)⟩
              subst hp_eq
              rcases hT.anc_comparable_of_anc ⟨T.fst_mem_V hpy, hyu.2.1, hpu⟩
                  ⟨T.fst_mem_V hpy, T.snd_mem_V hvc₂, hqc₂⟩ with huc₂ | hc₂u
              · exact huc₂
              · by_cases huc₂_eq : u = c₂
                · exact huc₂_eq.symm ▸ T.anc_refl (T.snd_mem_V hvc₂)
                · exact (hT.isShortcutFree v c₂
                    ⟨hvc₂, u, hyu.2.1, ⟨hc₂u, Ne.symm huc₂_eq⟩, hstr_uv⟩).elim
        rcases hT.anc_comparable_of_anc hstep_c₁ hstep_c₂ with hc₁₂ | hc₂₁
        · rcases ReflTransGen.cases_tail hc₁₂.2.2 with hEq | ⟨p, hc₂p, hpc₁⟩
          · exact hc₂_ne hEq.symm
          · have hpv : p = v := by
              by_contra hpv
              have hsub : ({p, v} : Finset V) ⊆ T.inNeighbors c₁ := by
                intro z hz
                rcases mem_insert.mp hz with rfl | hz'
                · exact mem_inNeighbors.mpr hpc₁
                · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hvc₁
              exact hT.2 c₁ (T.snd_mem_V hvc₁)
                ⟨T.snd_mem_V hvc₁, (card_pair hpv).symm.le.trans (card_le_card hsub)⟩
            subst p
            exact (T.strictAnc_of_mem_E hvc₂).2
              (T.anc_antisymm (T.anc_of_mem_E hvc₂) ⟨hvV, T.snd_mem_V hvc₂, hc₂p⟩)
        · rcases ReflTransGen.cases_tail hc₂₁.2.2 with hEq | ⟨p, hc₁p, hpc₂⟩
          · exact hc₂_ne hEq
          · have hpv : p = v := by
              by_contra hpv
              have hsub : ({p, v} : Finset V) ⊆ T.inNeighbors c₂ := by
                intro z hz
                rcases mem_insert.mp hz with rfl | hz'
                · exact mem_inNeighbors.mpr hpc₂
                · exact mem_singleton.mp hz' ▸ mem_inNeighbors.mpr hvc₂
              exact hT.2 c₂ (T.snd_mem_V hvc₂)
                ⟨T.snd_mem_V hvc₂, (card_pair hpv).symm.le.trans (card_le_card hsub)⟩
            subst p
            exact (T.strictAnc_of_mem_E hvc₁).2
              (T.anc_antisymm (T.anc_of_mem_E hvc₁) ⟨hvV, T.snd_mem_V hvc₁, hc₁p⟩)
    · exact hvu

/-- Every strong-phylogenetic, shortcut-free, level-1 network is 2-lca-relevant
(`\cite[Prop~20]{Hellmuth2023}`). -/
theorem IsLevelOne.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree
    [DecidableEq V] {N : DAG V}
    (hL1 : N.IsLevelOne) (hSP : N.IsStrongPhylogenetic) (hSF : N.IsShortcutFree) :
    N.IsTwoLCARelevant := by
  have hTC : N.IsTreeChild := hL1.isTreeChild_of_isPhylogenetic hSP.isPhylogenetic
  have h2P : N.HasTwoLCAProperty := hL1.hasTwoLCAProperty
  intro v hvV
  by_cases hvL : v ∈ N.leaves
  · exact ⟨v, hvL, v, hvL, N.isUniqueLCA_self hvV⟩
  · have hout_pos : 0 < N.outdeg v := by
      by_contra h0
      exact hvL (mem_leaves.mpr ⟨hvV, Nat.eq_zero_of_not_pos h0⟩)
    have hout_ne1 : N.outdeg v ≠ 1 := hSP v hvV
    obtain ⟨c₁, hc₁_out⟩ := card_pos.mp hout_pos
    have hvc₁ : (v, c₁) ∈ N.E := mem_outNeighbors.mp hc₁_out
    have hpos₂ : 0 < ((N.outNeighbors v).erase c₁).card := by
      rw [card_erase_of_mem hc₁_out]
      change 0 < N.outdeg v - 1
      omega
    obtain ⟨c₂, hc₂_er⟩ := card_pos.mp hpos₂
    rcases mem_erase.mp hc₂_er with ⟨hc₂_ne, hc₂_out⟩
    have hvc₂ : (v, c₂) ∈ N.E := mem_outNeighbors.mp hc₂_out
    have hc₁V : c₁ ∈ N.V := N.snd_mem_V hvc₁
    have hc₂V : c₂ ∈ N.V := N.snd_mem_V hvc₂
    obtain ⟨x, hxL, hxc₁, hprop₁⟩ := hTC.exists_tree_leaf hc₁V
    obtain ⟨y, hyL, hyc₂, hprop₂⟩ := hTC.exists_tree_leaf hc₂V
    obtain ⟨u, huLCA⟩ := h2P x hxL y hyL
    refine ⟨x, hxL, y, hyL, ?_⟩
    have huLeast := isUniqueLCA_iff_least.mp huLCA
    have huv : N.Anc u v := huLeast.2 v
      ⟨N.anc_trans hxc₁ (N.anc_of_mem_E hvc₁), N.anc_trans hyc₂ (N.anc_of_mem_E hvc₂)⟩
    have huV : u ∈ N.V := huv.1
    have hxu_mem : x ∈ N.cluster u := mem_cluster.mpr ⟨hxL, huLeast.1.1⟩
    have hyu_mem : y ∈ N.cluster u := mem_cluster.mpr ⟨hyL, huLeast.1.2⟩
    have hu_eq_v : u = v := by
      by_contra huv_ne
      have hSubC1 : c₁ = u → False := fun h_eq ↦ by
        rcases hprop₂ c₁ hc₁V (h_eq ▸ hyu_mem) with hc₂c₁ | hc₁c₂
        · exact hSF v c₂ ⟨hvc₂, c₁, hc₁V, ⟨hc₂c₁, hc₂_ne⟩, N.strictAnc_of_mem_E hvc₁⟩
        · exact hSF v c₁ ⟨hvc₁, c₂, hc₂V, ⟨hc₁c₂, Ne.symm hc₂_ne⟩, N.strictAnc_of_mem_E hvc₂⟩
      rcases hprop₁ u huV hxu_mem with hc₁u | huc₁
      · by_cases h_eq : c₁ = u
        · exact hSubC1 h_eq
        · exact hSF v c₁ ⟨hvc₁, u, huV, ⟨hc₁u, h_eq⟩, ⟨huv, huv_ne⟩⟩
      · rcases hprop₂ u huV hyu_mem with hc₂u | huc₂
        · by_cases h_eq : c₂ = u
          · rcases hprop₁ c₂ hc₂V (h_eq ▸ hxu_mem) with hc₁c₂ | hc₂c₁
            · exact hSF v c₁ ⟨hvc₁, c₂, hc₂V, ⟨hc₁c₂, Ne.symm hc₂_ne⟩, N.strictAnc_of_mem_E hvc₂⟩
            · exact hSF v c₂ ⟨hvc₂, c₁, hc₁V, ⟨hc₂c₁, hc₂_ne⟩, N.strictAnc_of_mem_E hvc₁⟩
          · exact hSF v c₂ ⟨hvc₂, u, huV, ⟨hc₂u, h_eq⟩, ⟨huv, huv_ne⟩⟩
        · have hy_in_c₁ : y ∈ N.cluster c₁ :=
            mem_cluster.mpr ⟨hyL, N.anc_trans huLeast.1.2 huc₁⟩
          rcases hprop₂ c₁ hc₁V hy_in_c₁ with hc₂c₁ | hc₁c₂
          · exact hSF v c₂ ⟨hvc₂, c₁, hc₁V, ⟨hc₂c₁, hc₂_ne⟩, N.strictAnc_of_mem_E hvc₁⟩
          · exact hSF v c₁ ⟨hvc₁, c₂, hc₂V, ⟨hc₁c₂, Ne.symm hc₂_ne⟩, N.strictAnc_of_mem_E hvc₂⟩
    rwa [hu_eq_v] at huLCA

end DAG

/-- The class of phylogenetic trees is encoded by $\trianglelefteq$, with $T = \mathrm{Reg}_2(T)$
for every phylogenetic tree $T$. -/
theorem isEncodedByRel_phylogenetic_trees :
    IsEncodedByRel {T : DAG V | T.IsTree ∧ T.IsPhylogenetic} := by
  classical
  exact isEncodedByRel_of_reg₂_iso_self fun T ⟨hT, hP⟩ ↦ by
    have heq : T.reg₂ = T :=
      ((T.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
        ⟨hT.isTwoLCARelevant_of_isPhylogenetic hP, hT.isShortcutFree⟩).symm
    rw [heq]
    exact DAG.Iso.refl T

/-- The class of strong-phylogenetic, shortcut-free, level-1 networks is encoded by
$\trianglelefteq$, with $N = \mathrm{Reg}_2(N)$ for every member. -/
theorem isEncodedByRel_strongPhylogenetic_shortcutFree_levelOne [DecidableEq V] :
    IsEncodedByRel {N : DAG V | N.IsStrongPhylogenetic ∧ N.IsShortcutFree ∧ N.IsLevelOne} :=
  isEncodedByRel_of_reg₂_iso_self fun N ⟨hSP, hSF, hL1⟩ ↦ by
    have heq : N.reg₂ = N :=
      ((N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
        ⟨hL1.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree hSP hSF, hSF⟩).symm
    rw [heq]
    exact DAG.Iso.refl N

/-- The class of regular level-1 networks is encoded by $\trianglelefteq$, with
$N = \mathrm{Reg}_2(N)$ for every regular level-1 network. -/
theorem isEncodedByRel_regular_levelOne [DecidableEq V] :
    IsEncodedByRel {N : DAG V | N.IsRegular ∧ N.IsLevelOne} := by
  have hEq : {N : DAG V | N.IsRegular ∧ N.IsLevelOne} =
      {N : DAG V | N.IsStrongPhylogenetic ∧ N.IsShortcutFree ∧ N.IsLevelOne} := by
    ext N
    exact DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne
  rw [hEq]
  exact isEncodedByRel_strongPhylogenetic_shortcutFree_levelOne

/-- Full combined statement of `\label{cor:treeLvl1-relG}`: for both phylogenetic trees and
regular (equivalently, strong-phylogenetic shortcut-free) level-1 networks, every member $N$ is
2-lca-relevant and satisfies $N = \mathrm{Reg}_2(N)$, and each class is encoded by
$\trianglelefteq$. -/
theorem cor_treeLvl1_relG [DecidableEq V] :
    ((∀ T : DAG V, T.IsTree ∧ T.IsPhylogenetic → T.IsTwoLCARelevant ∧ T = T.reg₂) ∧
      IsEncodedByRel {T : DAG V | T.IsTree ∧ T.IsPhylogenetic}) ∧
    ((∀ N : DAG V, N.IsRegular ∧ N.IsLevelOne ↔
        N.IsStrongPhylogenetic ∧ N.IsShortcutFree ∧ N.IsLevelOne) ∧
      (∀ N : DAG V, N.IsRegular ∧ N.IsLevelOne → N.IsTwoLCARelevant ∧ N = N.reg₂) ∧
      IsEncodedByRel {N : DAG V | N.IsRegular ∧ N.IsLevelOne}) := by
  refine ⟨⟨fun T ⟨hT, hP⟩ ↦ ?_, isEncodedByRel_phylogenetic_trees⟩,
    ⟨fun _ ↦ DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne,
      fun N hRL1 ↦ ?_, isEncodedByRel_regular_levelOne⟩⟩
  · have h2 := hT.isTwoLCARelevant_of_isPhylogenetic hP
    exact ⟨h2, (T.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2, hT.isShortcutFree⟩⟩
  · obtain ⟨hSP, hSF, hL1⟩ :=
      DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne.mp hRL1
    have h2 := hL1.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree hSP hSF
    exact ⟨h2, (N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2, hSF⟩⟩

/-! ### 4. Regular Networks with Binary Clustering Systems or Closed Weak Hierarchies -/

/-- Every closed weak hierarchy on $X$ is a binary clustering system
(`\cite[Prop.~3.1]{Barthelemy:2008}`). -/
theorem isBinaryClusterFamily_of_isClosedClusterFamily_of_isWeakHierarchy [DecidableEq V]
    {X : Finset V} {C : Finset (Finset V)}
    (hClosed : IsClosedClusterFamily X C) (hWH : IsWeakHierarchy X C) :
    IsBinaryClusterFamily X C := by
  classical
  have hLeast : ∀ S : Finset V, S.Nonempty → S ⊆ X → ∃ M, IsUniqueMinimalCluster C S M := by
    intro S hSne hSX
    let F := C.filter (fun A ↦ S ⊆ A)
    have hXF : X ∈ F := mem_filter.mpr ⟨hClosed.1.2.2.2, hSX⟩
    have hFne : F.Nonempty := ⟨X, hXF⟩
    have hF_inter : ∀ G : Finset (Finset V), G ⊆ F → G.Nonempty →
        ∃ M ∈ C, S ⊆ M ∧ ∀ A ∈ G, M ⊆ A := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _ hne; exact (not_nonempty_empty hne).elim
      | @insert A G' haG ih =>
        intro hsub _
        rcases mem_filter.mp (hsub (mem_insert_self A G')) with ⟨hAC, hSA⟩
        by_cases hG'ne : G'.Nonempty
        · obtain ⟨M', hM'C, hSM', hM'all⟩ := ih ((subset_insert A G').trans hsub) hG'ne
          have hAM'ne : (A ∩ M').Nonempty := by
            rcases hSne with ⟨s, hs⟩
            exact ⟨s, mem_inter.mpr ⟨hSA hs, hSM' hs⟩⟩
          refine ⟨A ∩ M', hClosed.2 A hAC M' hM'C hAM'ne, subset_inter hSA hSM', fun B hB ↦ ?_⟩
          rcases mem_insert.mp hB with rfl | hBG'
          · exact inter_subset_left
          · exact inter_subset_right.trans (hM'all B hBG')
        · rw [not_nonempty_iff_eq_empty] at hG'ne
          subst hG'ne
          exact ⟨A, hAC, hSA, fun B hB ↦ (mem_singleton.mp hB) ▸ Subset.rfl⟩
    obtain ⟨M₀, hM₀C, hSM₀, hM₀all⟩ := hF_inter F Subset.rfl hFne
    refine ⟨M₀, ⟨hM₀C, hSM₀, fun M' hM'C hSM' hsub ↦ Subset.antisymm hsub
      (hM₀all M' (mem_filter.mpr ⟨hM'C, hSM'⟩))⟩, fun M' hM' ↦
      (hM'.2.2 M₀ hM₀C hSM₀ (hM₀all M' (mem_filter.mpr ⟨hM'.1, hM'.2.1⟩))).symm⟩
  refine ⟨hClosed.1, fun x hx y hy ↦ hLeast (pairSet x y) (pairSet_nonempty x y)
    (subset_of_mem_pairs2 (pairSet_mem_pairs2 hx hy)), fun M hMC ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hPairSub : ∀ x ∈ M, ∀ y ∈ M,
      ∃ D, IsUniqueMinimalCluster C (pairSet x y) D ∧ D ⊂ M := by
    intro x hx y hy
    obtain ⟨M₀, hM₀⟩ := hLeast (pairSet x y) (pairSet_nonempty x y)
      ((subset_of_mem_pairs2 (pairSet_mem_pairs2 hx hy)).trans (hClosed.1.1 M hMC))
    have hM₀_le_M : M₀ ⊆ M := by
      have hInter_ne : (M₀ ∩ M).Nonempty := ⟨x, mem_inter.mpr ⟨hM₀.1.2.1 (by simp), hx⟩⟩
      have hInterC : M₀ ∩ M ∈ C := hClosed.2 M₀ hM₀.1.1 M hMC hInter_ne
      have hSubInter : pairSet x y ⊆ M₀ ∩ M :=
        subset_inter hM₀.1.2.1 (subset_of_mem_pairs2 (pairSet_mem_pairs2 hx hy))
      have hEq := hM₀.1.2.2 (M₀ ∩ M) hInterC hSubInter inter_subset_left
      exact hEq ▸ inter_subset_right
    have hM₀_ne_M : M₀ ≠ M := fun heq ↦ hno x hx y hy (heq ▸ hM₀)
    exact ⟨M₀, hM₀, ssubset_of_subset_of_ne hM₀_le_M hM₀_ne_M⟩
  have hM_ne : M.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hMC
    exact hClosed.1.2.2.1 hMC
  obtain ⟨⟨x, y⟩, hxy_prod, hmax⟩ :=
    (M ×ˢ M).exists_maximalFor
      (fun p : V × V ↦ if hp : p.1 ∈ M ∧ p.2 ∈ M then
        (hPairSub p.1 hp.1 p.2 hp.2).choose.card else 0)
      ⟨(hM_ne.choose, hM_ne.choose), mem_product.mpr ⟨hM_ne.choose_spec, hM_ne.choose_spec⟩⟩
  rcases mem_product.mp hxy_prod with ⟨hxM, hyM⟩
  let A₁ := (hPairSub x hxM y hyM).choose
  have hA₁_spec := (hPairSub x hxM y hyM).choose_spec
  have hA₁_ssub : A₁ ⊂ M := hA₁_spec.2
  obtain ⟨z, hzM, hz_not_A₁⟩ := Finset.exists_of_ssubset hA₁_ssub
  let A₂ := (hPairSub x hxM z hzM).choose
  have hA₂_spec := (hPairSub x hxM z hzM).choose_spec
  let A₃ := (hPairSub y hyM z hzM).choose
  have hA₃_spec := (hPairSub y hyM z hzM).choose_spec
  have hval : ∀ a b (ha : a ∈ M) (hb : b ∈ M),
      (if hp : a ∈ M ∧ b ∈ M then (hPairSub a hp.1 b hp.2).choose.card else 0) =
        (hPairSub a ha b hb).choose.card := fun a b ha hb ↦ by
    rw [dite_eq_left ⟨ha, hb⟩]
  have hy_not_A₂ : y ∉ A₂ := by
    intro hyA₂
    have hsub : insert y A₁ ⊆ A₂ := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hwA₁
      · exact hyA₂
      · have hxyA₂ : pairSet x y ⊆ A₂ := by
          intro u hu
          rcases mem_pairSet.mp hu with rfl | rfl
          · exact hA₂_spec.1.1.2.1 (by simp)
          · exact hyA₂
        have hInter_ne : (A₁ ∩ A₂).Nonempty :=
          ⟨x, mem_inter.mpr ⟨hA₁_spec.1.1.2.1 (by simp), hxyA₂ (by simp)⟩⟩
        have hEq := hA₁_spec.1.1.2.2 (A₁ ∩ A₂)
          (hClosed.2 A₁ hA₁_spec.1.1.1 A₂ hA₂_spec.1.1.1 hInter_ne)
          (subset_inter hA₁_spec.1.1.2.1 hxyA₂) inter_subset_left
        exact (inter_eq_left.mp hEq) hwA₁
    have hlt : A₁.card < A₂.card :=
      (card_lt_card (ssubset_insert hz_not_A₁)).trans_le (card_le_card
        (by
          intro w hw
          rcases mem_insert.mp hw with rfl | hwA₁
          · exact hA₂_spec.1.1.2.1 (by simp)
          · exact hsub (mem_insert_of_mem hwA₁)))
    have hle := @hmax (x, z) (mem_product.mpr ⟨hxM, hzM⟩) (by
      dsimp only
      rw [hval x z hxM hzM, hval x y hxM hyM]
      exact hlt.le)
    dsimp only [A₁, A₂] at hle hlt
    rw [hval x z hxM hzM, hval x y hxM hyM] at hle
    omega
  have hx_not_A₃ : x ∉ A₃ := by
    intro hxA₃
    have hxyA₃ : pairSet x y ⊆ A₃ := by
      intro u hu
      rcases mem_pairSet.mp hu with rfl | rfl
      · exact hxA₃
      · exact hA₃_spec.1.1.2.1 (by simp)
    have hInter_ne : (A₁ ∩ A₃).Nonempty :=
      ⟨x, mem_inter.mpr ⟨hA₁_spec.1.1.2.1 (by simp), hxyA₃ (by simp)⟩⟩
    have hEq := hA₁_spec.1.1.2.2 (A₁ ∩ A₃)
      (hClosed.2 A₁ hA₁_spec.1.1.1 A₃ hA₃_spec.1.1.1 hInter_ne)
      (subset_inter hA₁_spec.1.1.2.1 hxyA₃) inter_subset_left
    have hA₁_le_A₃ : A₁ ⊆ A₃ := inter_eq_left.mp hEq
    have hlt : A₁.card < A₃.card :=
      (card_lt_card (ssubset_insert hz_not_A₁)).trans_le (card_le_card fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hwA₁
        · exact hA₃_spec.1.1.2.1 (by simp)
        · exact hA₁_le_A₃ hwA₁)
    have hle := @hmax (y, z) (mem_product.mpr ⟨hyM, hzM⟩) (by
      dsimp only
      rw [hval y z hyM hzM, hval x y hxM hyM]
      exact hlt.le)
    dsimp only [A₁, A₃] at hle hlt
    rw [hval y z hyM hzM, hval x y hxM hyM] at hle
    omega
  rcases hWH.2 A₁ hA₁_spec.1.1.1 A₂ hA₂_spec.1.1.1 A₃ hA₃_spec.1.1.1 with h12 | h13 | h23
  · have hx12 : x ∈ A₁ ∩ A₂ :=
      mem_inter.mpr ⟨hA₁_spec.1.1.2.1 (by simp), hA₂_spec.1.1.2.1 (by simp)⟩
    rw [← h12] at hx12
    exact hx_not_A₃ (mem_inter.mp hx12).2
  · have hy13 : y ∈ A₁ ∩ A₃ :=
      mem_inter.mpr ⟨hA₁_spec.1.1.2.1 (by simp), hA₃_spec.1.1.2.1 (by simp)⟩
    rw [← h13] at hy13
    exact hy_not_A₂ (mem_inter.mp (mem_inter.mp hy13).1).2
  · have hz23 : z ∈ A₂ ∩ A₃ :=
      mem_inter.mpr ⟨hA₂_spec.1.1.2.1 (by simp), hA₃_spec.1.1.2.1 (by simp)⟩
    rw [← h23] at hz23
    exact hz_not_A₁ (mem_inter.mp (mem_inter.mp hz23).1).1

namespace DAG

/-- Every regular network whose clustering system is binary (or is a closed weak hierarchy)
is 2-lca-relevant and has the 2-lca-property. -/
theorem IsRegular.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily
    {N : DAG V} (hreg : N.IsRegular)
    (hBin : IsBinaryClusterFamily N.leaves N.clusters) :
    N.IsTwoLCARelevant ∧ N.HasTwoLCAProperty := by
  classical
  have hUMC_iff : ∀ {x y : V} {u : V}, x ∈ N.leaves → y ∈ N.leaves → u ∈ N.V →
      (N.IsUniqueLCA x y u ↔ IsUniqueMinimalCluster N.clusters (pairSet x y) (N.cluster u)) := by
    intro x y u hx hy huV
    have hCA_iff : ∀ w ∈ N.V, N.IsCommonAnc x y w ↔ pairSet x y ⊆ N.cluster w := by
      intro w hwV
      rw [isCommonAnc_def, hreg.anc_iff_cluster_subset (N.leaves_subset_V hx) hwV,
        hreg.anc_iff_cluster_subset (N.leaves_subset_V hy) hwV, N.cluster_leaf hx,
        N.cluster_leaf hy, singleton_subset_iff, singleton_subset_iff]
      refine ⟨fun ⟨hxw, hyw⟩ z hz ↦ ?_,
        fun hsub ↦ ⟨hsub (mem_pairSet.mpr (Or.inl rfl)), hsub (mem_pairSet.mpr (Or.inr rfl))⟩⟩
      rcases mem_pairSet.mp hz with rfl | rfl
      · exact hxw
      · exact hyw
    rw [isUniqueLCA_iff_least, isUniqueMinimalCluster_iff, isMinimalCluster_iff]
    refine ⟨fun ⟨hCAu, hleast⟩ ↦ ?_, fun ⟨⟨_, hsub_u, hmin⟩, _⟩ ↦ ?_⟩
    · refine ⟨⟨mem_clusters.mpr ⟨u, huV, rfl⟩, (hCA_iff u huV).mp hCAu,
        fun M' hM'C hsub hsub' ↦ ?_⟩, fun M' hM' ↦ ?_⟩
      · rcases mem_clusters.mp hM'C with ⟨w, hwV, rfl⟩
        have huw : N.Anc u w := hleast w ((hCA_iff w hwV).mpr hsub)
        exact Subset.antisymm hsub' (N.cluster_mono huw)
      · rcases mem_clusters.mp hM'.1 with ⟨w, hwV, rfl⟩
        have huw : N.Anc u w := hleast w ((hCA_iff w hwV).mpr hM'.2.1)
        exact (hM'.2.2 (N.cluster u) (mem_clusters.mpr ⟨u, huV, rfl⟩)
          ((hCA_iff u huV).mp hCAu) (N.cluster_mono huw)).symm
    · refine ⟨(hCA_iff u huV).mpr hsub_u, fun w hwCA ↦ ?_⟩
      have hwV : w ∈ N.V := hwCA.1.2.1
      have hInter_sub : pairSet x y ⊆ N.cluster w := (hCA_iff w hwV).mp hwCA
      obtain ⟨M₀, hM₀⟩ := hBin.2.1 x hx y hy
      have hM₀_eq : M₀ = N.cluster u := (hM₀.2 (N.cluster u)
        ⟨mem_clusters.mpr ⟨u, huV, rfl⟩, hsub_u, hmin⟩).symm
      have hSub_M₀ : M₀ ⊆ N.cluster w := by
        let F := N.clusters.filter (fun D ↦ pairSet x y ⊆ D ∧ D ⊆ N.cluster w)
        have hwF : N.cluster w ∈ F :=
          mem_filter.mpr ⟨mem_clusters.mpr ⟨w, hwV, rfl⟩, hInter_sub, Subset.rfl⟩
        obtain ⟨D₀, hD₀F, hD₀min⟩ := F.exists_minimal ⟨N.cluster w, hwF⟩
        rcases mem_filter.mp hD₀F with ⟨hD₀C, hxyD₀, hD₀w⟩
        have hD₀_isMin : IsMinimalCluster N.clusters (pairSet x y) D₀ :=
          ⟨hD₀C, hxyD₀, fun D' hD'C hxyD' hD'D₀ ↦
            Subset.antisymm hD'D₀
              (hD₀min (mem_filter.mpr ⟨hD'C, hxyD', hD'D₀.trans hD₀w⟩) hD'D₀)⟩
        exact (hM₀.2 D₀ hD₀_isMin).symm ▸ hD₀w
      exact (hreg.anc_iff_cluster_subset huV hwV).mpr (hM₀_eq ▸ hSub_M₀)
  refine ⟨fun v hvV ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases hBin.2.2 (N.cluster v) (mem_clusters.mpr ⟨v, hvV, rfl⟩) with ⟨x, hxC, y, hyC, hUMC⟩
    have hxL : x ∈ N.leaves := (mem_cluster.mp hxC).1
    have hyL : y ∈ N.leaves := (mem_cluster.mp hyC).1
    exact ⟨x, hxL, y, hyL, (hUMC_iff hxL hyL hvV).mpr hUMC⟩
  · obtain ⟨M₀, hM₀⟩ := hBin.2.1 x hx y hy
    rcases mem_clusters.mp hM₀.1.1 with ⟨u, huV, rfl⟩
    exact ⟨u, (hUMC_iff hx hy huV).mpr hM₀⟩

/-- Every regular network whose clustering system is a closed weak hierarchy is 2-lca-relevant
and has the 2-lca-property. -/
theorem IsRegular.isTwoLCARelevant_and_hasTwoLCAProperty_of_isClosedWeakHierarchy
    [DecidableEq V] {N : DAG V} (hreg : N.IsRegular)
    (hClosed : IsClosedClusterFamily N.leaves N.clusters)
    (hWH : IsWeakHierarchy N.leaves N.clusters) :
    N.IsTwoLCARelevant ∧ N.HasTwoLCAProperty :=
  hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily
    (isBinaryClusterFamily_of_isClosedClusterFamily_of_isWeakHierarchy hClosed hWH)

end DAG

/-- The class of regular networks with binary clustering systems is encoded by $\trianglelefteq$. -/
theorem isEncodedByRel_regular_binary_clusters :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsRegular ∧
      IsBinaryClusterFamily N.leaves N.clusters} :=
  isEncodedByRel_of_reg₂_iso_self fun N ⟨_, hreg, hBin⟩ ↦ by
    have h2 := (hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin).1
    have heq : N.reg₂ = N :=
      ((N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2, hreg.isShortcutFree⟩).symm
    rw [heq]
    exact DAG.Iso.refl N

/-- The class of regular networks whose clustering systems are closed weak hierarchies is encoded
by $\trianglelefteq$. -/
theorem isEncodedByRel_regular_closed_weakHierarchy [DecidableEq V] :
    IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsRegular ∧
      IsClosedClusterFamily N.leaves N.clusters ∧ IsWeakHierarchy N.leaves N.clusters} :=
  isEncodedByRel_of_reg₂_iso_self fun N ⟨_, hreg, hClosed, hWH⟩ ↦ by
    have h2 :=
      (hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isClosedWeakHierarchy hClosed hWH).1
    have heq : N.reg₂ = N :=
      ((N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨h2, hreg.isShortcutFree⟩).symm
    rw [heq]
    exact DAG.Iso.refl N

/-- Full combined statement of `\label{cor:regular-binary-encoded}`: for both regular networks
with binary clustering systems and regular networks whose clustering systems are closed weak
hierarchies, every member $N$ satisfies $N = \mathrm{Reg}_2(N)$, and each class is encoded by
$\trianglelefteq$. -/
theorem cor_regular_binary_encoded [DecidableEq V] :
    ((∀ N : DAG V, N.IsNetwork ∧ N.IsRegular ∧ IsBinaryClusterFamily N.leaves N.clusters →
        N = N.reg₂) ∧
      IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsRegular ∧
        IsBinaryClusterFamily N.leaves N.clusters}) ∧
    ((∀ N : DAG V, N.IsNetwork ∧ N.IsRegular ∧
          IsClosedClusterFamily N.leaves N.clusters ∧ IsWeakHierarchy N.leaves N.clusters →
        N = N.reg₂) ∧
      IsEncodedByRel {N : DAG V | N.IsNetwork ∧ N.IsRegular ∧
        IsClosedClusterFamily N.leaves N.clusters ∧ IsWeakHierarchy N.leaves N.clusters}) :=
  ⟨⟨fun N ⟨_, hreg, hBin⟩ ↦ (N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
      ⟨(hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin).1,
        hreg.isShortcutFree⟩,
    isEncodedByRel_regular_binary_clusters⟩,
   ⟨fun N ⟨_, hreg, hCl, hWH⟩ ↦ (N.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp
      ⟨(hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isClosedWeakHierarchy hCl hWH).1,
        hreg.isShortcutFree⟩,
    isEncodedByRel_regular_closed_weakHierarchy⟩⟩

/-- Polynomial-size unique reconstruction from $\trianglelefteq_G$:
for every DAG $G$ in any of the encoded classes from
`\label{thm:scfree-2lcarel=>encoded_NEW}`, and
`\label{cor:regular-binary-encoded}`, $G$ is leaf-map isomorphic to the canonical DAG
`sumCanonicalDAG G.lcaRel` constructed solely from $\trianglelefteq_G$, with
$|V| \le |\mathcal{P}_2(\mathrm{leaves}(G))| \le |\mathrm{leaves}(G)|^2$ and
$|E| \le |\mathrm{leaves}(G)|^4$. -/
theorem poly_reconstruct_from_lcaRel [DecidableEq V] {G : DAG V}
    (hClass : (G.IsShortcutFree ∧ G.IsTwoLCARelevant) ∨
      (G.IsTree ∧ G.IsPhylogenetic) ∨
      (G.IsRegular ∧ G.IsLevelOne) ∨
      (G.IsStrongPhylogenetic ∧ G.IsShortcutFree ∧ G.IsLevelOne) ∨
      (G.IsNetwork ∧ G.IsRegular ∧ IsBinaryClusterFamily G.leaves G.clusters) ∨
      (G.IsNetwork ∧ G.IsRegular ∧
        IsClosedClusterFamily G.leaves G.clusters ∧ IsWeakHierarchy G.leaves G.clusters)) :
    G.LeafMapIso (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty) Sum.inl ∧
      (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).V.card ≤
        (pairs2 G.leaves).card ∧
      (pairs2 G.leaves).card ≤ G.leaves.card ^ 2 ∧
      (sumCanonicalDAG G.lcaRel G.relQuotient_lcaRel_nonempty).E.card ≤ G.leaves.card ^ 4 := by
  have hSF2 : G.IsShortcutFree ∧ G.IsTwoLCARelevant := by
    rcases hClass with h1 | ⟨hT, hP⟩ | hRL1 | ⟨hSP, hSF, hL1⟩ | ⟨_, hreg, hBin⟩ |
        ⟨_, hreg, hCl, hWH⟩
    · exact h1
    · exact ⟨hT.isShortcutFree, hT.isTwoLCARelevant_of_isPhylogenetic hP⟩
    · obtain ⟨hSP, hSF, hL1⟩ :=
        DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne.mp hRL1
      exact ⟨hSF, hL1.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree hSP hSF⟩
    · exact ⟨hSF, hL1.isTwoLCARelevant_of_isStrongPhylogenetic_of_isShortcutFree hSP hSF⟩
    · exact ⟨hreg.isShortcutFree,
        (hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily hBin).1⟩
    · exact ⟨hreg.isShortcutFree,
        (hreg.isTwoLCARelevant_and_hasTwoLCAProperty_of_isClosedWeakHierarchy hCl hWH).1⟩
  have hreg_eq : G.reg₂ = G :=
    ((G.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂).mp ⟨hSF2.2, hSF2.1⟩).symm
  have hLMI := G.reg₂_leafMapIso_sumCanonicalDAG_lcaRel
  rw [hreg_eq] at hLMI
  exact ⟨hLMI, G.sumCanonicalDAG_lcaRel_card_bounds⟩

end EncodingPrinciple
end Papers.arxiv_2606_16963
