# Encoding Phylogenetic Networks with Least Common Ancestor Constraints (`arXiv:2606.16963v1`)

Lean 4 formalization of *Encoding Phylogenetic Networks with Least Common Ancestor Constraints* by
Marc Hellmuth, Anna Lindeberg, and Vincent Moulton (`arXiv:2606.16963v1`).

## Source & Attribution

- **Title**: *Encoding Phylogenetic Networks with Least Common Ancestor Constraints*
- **Author(s)**: Marc Hellmuth, Anna Lindeberg, Vincent Moulton
- **Copyright**: Copyright © 2026 Marc Hellmuth, Anna Lindeberg, Vincent Moulton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16963 (`arXiv:2606.16963v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, observations, propositions, theorems, corollaries, polynomial-size
reconstruction constructions, and figure counterexamples/separations in `arXiv:2606.16963v1` are
proved inside `namespace Papers.arxiv_2606_16963` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero conditional
conjecture hypotheses. Cited background lemmas used in the paper's proofs (including properties of
shortcut removal, vertex suppression, regular Hasse networks, closed property-(L) clustering
systems, binary cluster families vs. closed weak hierarchies, unique maximal vertices of biconnected
components, and level-1 unique LCAs) are proved directly from first principles under standard Lean
axioms. Polynomial-time reconstruction claims in `\label{prop:some-properties}`, and
`\label{thm:classes-poly-recover-from-rel3}` are formalized via explicit finite operators
(`sumCanonicalDAG`, `plusClosureStep`, `plusClosureIter`, `DAG.reinsertSeparatedHybrids`) paired
with polynomial iteration, vertex, and arc cardinality bounds in $|X|$. See `## Formalization Notes` (`None.`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_16963/Defs.lean` | Pair sets $\mathcal{P}_2(X)$, support $\mathrm{supp}_R$ / $\mathrm{supp}_R^+$, clustering systems (closed, weak hierarchy, hierarchy, property (L), binary), finite DAGs `DAG V` (bridged via `DAG.toDigraph` to `Digraph G.V`), ancestor orders, unique LCAs, and structural classes (network, tree, phylogenetic, strong-phylogenetic, separated, binary, tree-child, shortcut-free, normal, level-1, 2-lca-relevant, 2-lca-property). |
| `Papers/arxiv_2606_16963/Operators.lean` | Shortcut removal $G^-$, leaf-preserving DAG isomorphisms (`DAG.Iso`, `DAG.GraphIso`), cluster systems $\mathfrak{C}(G)$ and $\mathfrak{C}^{\mathfrak{lca}_2}(G)$, subset Hasse diagrams, regularity, vertex suppression $G \ominus W$, 2-regularization $\mathrm{Reg}_2(G)$, LCA relations ($\trianglelefteq_G$, $\blacktriangleleft_G$, $\trianglelefteq_G^3$, $\blacktriangleleft_G^3$), and encoding predicates. |
| `Papers/arxiv_2606_16963/Basics.lean` | Shortcut-removal invariance, cluster isomorphism of regular DAGs, suppression invariance, subclass encoding inheritance, and equivalence of $\trianglelefteq$ and $\blacktriangleleft$ on a fixed leaf set. |
| `Papers/arxiv_2606_16963/CanonicalDAGDef.lean` | Quotient set $\mathcal{Q}_R$ and induced order $\sqsubseteq$, same-vertex-type canonical DAG `canonicalDAG` (`[Infinite V]`), and disjoint-union canonical DAG `sumCanonicalDAG` with explicit vertex/arc bounds (`sumCanonicalDAG_card_bounds`). |
| `Papers/arxiv_2606_16963/CanonicalDAG.lean` | Cross-type leaf-preserving isomorphism `DAG.LeafMapIso`, characterizations via $G^- = \mathrm{Reg}_2(G)$ and $G = \mathrm{Reg}_2(G)$, structural and cardinality properties of $\mathrm{Reg}_2(G)$ and $\mathscr{G}_{\trianglelefteq_G}$, and canonical isomorphism $\mathrm{Reg}_2(G) \simeq \mathscr{G}_{\trianglelefteq_G}$. |
| `Papers/arxiv_2606_16963/LevelOneNetworks.lean` | Undirected biconnected-component properties of level-1 networks (`DAG.IsNetwork.unique_isMaximalIn_of_isBiconnectedComponent`), normality of phylogenetic shortcut-free level-1 networks, the 2-lca-property for level-1 networks, and closed/property-(L) clusters of level-1 networks. |
| `Papers/arxiv_2606_16963/EncodingPrinciple.lean` | Canonical characterizations of trees and level-1 networks, the general encoding principle via $\mathrm{Reg}_2$, $\trianglelefteq$-encoding of shortcut-free 2-lca-relevant DAGs, phylogenetic trees, level-1 networks, and regular networks with binary or closed weak-hierarchy clustering systems, and polynomial-size reconstruction from $\trianglelefteq_G$ (`\label{thm:scfree-2lcarel=>encoded_NEW}`–`\label{thm:poly-from-rel}`). |
| `Papers/arxiv_2606_16963/NormalNetworks.lean` | 2-lca-relevance and canonical isomorphism for strong-phylogenetic normal networks, out-degree-1 vertex suppression in normal networks, hybrid reinsertion (`DAG.reinsertSeparatedHybrids`), and $\trianglelefteq$-encoding of separated phylogenetic normal, binary normal, and shortcut-free separated/binary level-1 networks. |
| `Papers/arxiv_2606_16963/TripleEncoding.lean` | Equivalence of $\trianglelefteq$ and $\trianglelefteq^3$ under the 2-lca-property, closure rules $\mathrm{(R1)}$–$\mathrm{(R3)}$ and $\mathrm{cl}_+$, recovery $(\trianglelefteq_G^{3,X})_+ = \trianglelefteq_G$ and $\mathrm{Reg}_2(G) \simeq \mathscr{G}_{(\trianglelefteq_G^{3,X})_+}$, and encoding plus polynomial-size reconstruction from $\trianglelefteq_G^3$ across all ten classes. |
| `Papers/arxiv_2606_16963/Counterexamples.lean` | Concrete pairwise-LCA counterexamples and separation witnesses from `\label{cor:relIFFsrel}` and Figures 1, 3, and 4. |
| `Papers/arxiv_2606_16963/TripleCounterexamples.lean` | Triple-encoding counterexamples from Figures 5, 6, and 7. |
| `Papers/arxiv_2606_16963/FigureTwo.lean` | All 12 classes and 15 solid inclusion arrows of Figure 2 (`\label{fig:class-inclusions}`, `fig2_class_inclusions`), exact Box 1 witness (`fig2_sf2lcaRelBox_witness`), strict properness (`⊂`) of all 15 inclusion arrows (`fig2_examples_and_strict_inclusions`), and joint intended-domain non-vacuity (`intended_domain_nonvacuity`). |

## Source Correspondence Summary

| Source Item | Lean Declaration(s) |
|:--- |:--- |
| `\label{lem:properties-SF-G_NEW}` | `DAG.properties_shortcutFree` (`Basics.lean`) |
| `\label{def:regular-N}` | `DAG.IsRegular`, `DAG.isRegular_iff` (`Operators.lean`) |
| `\label{obs:regular-same-clusters=>iso}` | `DAG.iso_of_isRegular_of_clusters_eq` (`Basics.lean`) |
| `\label{fig:class-inclusions}` | `fig2_class_inclusions`, `fig2_sf2lcaRelBox_witness`, `fig2_examples_and_strict_inclusions` (`FigureTwo.lean`) |
| `\label{def:ominus}` | `DAG.ominus` (`Operators.lean`) |
| `\label{lem:ominus-basics}` | `DAG.ominus_basics` (`Basics.lean`) |
| `\label{obs:subclass-inherits-encoding}` | `IsEncodedByRel.mono`, `IsEncodedByStrictRel.mono`, `IsEncodedByRel3.mono`, `IsEncodedByStrictRel3.mono` (`Basics.lean`) |
| `\label{prop:rel=srel}` | `DAG.lcaRel_eq_iff_strictLcaRel_eq` (`Basics.lean`) |
| `\label{cor:relIFFsrel}` | `isEncodedByRel_iff_isEncodedByStrictRel`, `edgelessPair_encodedByRel_not_strictRel` (`Basics.lean`, `Counterexamples.lean`) |
| `\label{def:qset}` | `relEquivClass`, `relQuotient`, `relQuotientLe`, `canonicalDAG`, `sumCanonicalDAG`, `sumCanonicalDAG_card_bounds` (`CanonicalDAGDef.lean`) |
| `\label{lem:scfree-2lcarel}` | `DAG.isTwoLCARelevant_iff_shortcutFree_eq_reg₂`, `DAG.isTwoLCARelevant_and_isShortcutFree_iff_eq_reg₂` (`CanonicalDAG.lean`) |
| `\label{prop:some-properties}` | `DAG.reg₂_and_canonicalDAG_properties`, `DAG.sumCanonicalDAG_lcaRel_card_bounds` (`CanonicalDAG.lean`) |
| `\label{thm:cluster-iso-of-canG_NEW}` | `DAG.cluster_iso_of_canonicalDAG`, `DAG.reg₂_iso_canonicalDAG_lcaRel`, `DAG.reg₂_leafMapIso_sumCanonicalDAG_lcaRel` (`CanonicalDAG.lean`) |
| `\label{cor:canon-trees}` | `DAG.canon_trees_tfae`, `DAG.canon_trees_sumCanonicalDAG_tfae` (`EncodingPrinciple.lean`) |
| `\label{cor:canon-lvl1}` | `DAG.canon_lvl1_tfae`, `DAG.canon_lvl1_sumCanonicalDAG_tfae` (`EncodingPrinciple.lean`) |
| `\label{thm:GsimH=>rel=rel=>ominus-sim_NEW}` | `DAG.lcaRel_eq_and_reg₂_iso` (`EncodingPrinciple.lean`) |
| `\label{cor:encoding-via-prune}` | `isEncodedByRel_of_reg₂_iso_imp_iso` (`EncodingPrinciple.lean`) |
| `\label{cor:encoding-reg2-fixes}` | `isEncodedByRel_of_reg₂_iso_self` (`EncodingPrinciple.lean`) |
| `\label{thm:scfree-2lcarel=>encoded_NEW}` | `isEncodedByRel_shortcutFree_twoLCARelevant` (`EncodingPrinciple.lean`) |
| `\label{cor:treeLvl1-relG}` | `cor_treeLvl1_relG`, `DAG.isRegular_and_isLevelOne_iff_isStrongPhylogenetic_isShortcutFree_isLevelOne` (`EncodingPrinciple.lean`) |
| `\label{thm:regular-binary-is-2lca}` | `DAG.IsRegular.isTwoLCARelevant_and_hasTwoLCAProperty_of_isBinaryClusterFamily`, `DAG.IsRegular.isTwoLCARelevant_and_hasTwoLCAProperty_of_isClosedWeakHierarchy` (`EncodingPrinciple.lean`) |
| `\label{cor:regular-binary-encoded}` | `cor_regular_binary_encoded` (`EncodingPrinciple.lean`) |
| `\label{thm:poly-from-rel}` | `poly_reconstruct_from_lcaRel` (`EncodingPrinciple.lean`) |
| `\label{thm:str-normal=>iso-to-canonical_NEW}` | `str_normal_iso_to_canonical`, `str_normal_leafMapIso_sumCanonicalDAG` (`NormalNetworks.lean`) |
| `\label{lem:ominus-outdeg1-normal}` | `DAG.ominus_outdeg1_normal` (`NormalNetworks.lean`) |
| `\label{thm:sep-normal=>encoded_NEW}` | `isEncodedByRel_separated_phylogenetic_normal`, `DAG.IsNormal.leafMapIso_reinsertSeparatedHybrids_sumCanonicalDAG` (`NormalNetworks.lean`) |
| `\label{prop:phyloSFlvl1=>normal}` | `DAG.isNormal_of_isPhylogenetic_isShortcutFree_isLevelOne` (`LevelOneNetworks.lean`) |
| `\label{cor:normal-rel}` | `cor_normal_rel` (`NormalNetworks.lean`) |
| `\label{thm:3-rel-encodes-under-2lca}` | `DAG.lcaRel_eq_of_lcaRel3_eq_of_hasTwoLCAProperty`, `isEncodedByRel3_of_isEncodedByRel_of_hasTwoLCAProperty` (`TripleEncoding.lean`) |
| `\label{prop:lvl1=>2-lca-prop}` | `DAG.IsLevelOne.hasTwoLCAProperty` (`LevelOneNetworks.lean`) |
| `\label{def:rules}` | `relSupportPlus`, `IsReflRel`, `IsTransRel`, `IsCrossConsistent`, `IsPlusClosed`, `plusClosure`, `plusClosureStep`, `plusClosureIter` (`Defs.lean`, `TripleEncoding.lean`) |
| `\label{prop:rel3X-closure-recovers-rel}` | `DAG.plusClosure_lcaRel3X_eq_lcaRel`, `plusClosureIter_eq_plusClosure` (`TripleEncoding.lean`) |
| `\label{prop:rel3-recovers-reg}` | `DAG.reg₂_iso_canonicalDAG_plusClosure_lcaRel3X`, `DAG.reg₂_leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X` (`TripleEncoding.lean`) |
| `\label{cor:sf-2lca+-rel3}` | `DAG.iso_canonicalDAG_plusClosure_lcaRel3X_of_isShortcutFree_isTwoLCARelevant`, `DAG.leafMapIso_sumCanonicalDAG_plusClosure_lcaRel3X` (`TripleEncoding.lean`) |
| `\label{thm:classes-poly-recover-from-rel3}` | `thm_classes_subclass_inclusions`, `thm_classes_encodedByRel3`, `thm_classes_poly_recover_from_rel3` (`TripleEncoding.lean`) |
| Figures 1, 3, 4 | `fig1_noEncode`, `fig3_canonG_relG`, `fig4_normal_not_encoded` (`Counterexamples.lean`) |
| Figures 5, 6, 7 | `fig5_encodedByRel_not_rel3`, `fig5_networks_encodedByRel_not_rel3`, `fig6_binNormal_not_twoLCAProperty`, `fig7_encodedByRel3_not_strictRel3` (`TripleCounterexamples.lean`) |
