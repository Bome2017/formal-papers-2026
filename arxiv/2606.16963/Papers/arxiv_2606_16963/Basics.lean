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

public import Papers.arxiv_2606_16963.Operators

/-!
# Basic Properties of Shortcut Removal, Regular DAGs, the $\ominus$-Operator, and LCA Relations

This module formalizes the foundational properties and Section 2--3 results from Marc Hellmuth,
Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor
Constraints* (`arXiv:2606.16963v1`):

1. **Foundational cluster, LCA, and isomorphism lemmas**:
   minimal cluster characterizations `exists_isMinimalCluster_subset` and
   `isUniqueMinimalCluster_iff_least`, hierarchy implies weak hierarchy
   `IsHierarchy.isWeakHierarchy`, unique LCA characterizations `DAG.exists_isSetLCA_anc`,
   `DAG.isSetUniqueLCA_iff_least`, `DAG.isUniqueLCA_iff_least`, `DAG.isUniqueLCA_self`,
   equivalence properties of leaf-fixing isomorphism `DAG.Iso`, and preservation of ancestors,
   clusters, LCAs, and LCA relations under `DAG.Iso`.
2. **Shortcut removal, regular DAGs, and the $\ominus$-operator**:
   preservation of the ancestor relation, leaf set, and shortcut-freeness in $G^-$
   (`DAG.anc_shortcutFree_iff`, `DAG.shortcutFree_isShortcutFree`, `DAG.shortcutFree_leaves`,
   `DAG.properties_shortcutFree`), leaf-fixing isomorphism of regular DAGs with equal cluster
   systems (`DAG.iso_of_isRegular_of_clusters_eq`), commutativity and insertion properties of
   $G \ominus v$ / $G \ominus W$ (`DAG.ominusVert_comm`, `DAG.ominus_singleton`,
   `DAG.ominus_insert`), and `DAG.ominus_basics`.
3. **LCA relations and strict LCA relations**:
   inheritance of encoding by subclasses (`IsEncodedByRel.mono`, `IsEncodedByStrictRel.mono`,
   `IsEncodedByRel3.mono`, `IsEncodedByStrictRel3.mono`), leaf recovery from $\trianglelefteq_G$
   (`DAG.mem_leaves_iff_pairSet_self_mem_lcaRel`), equivalence of $\trianglelefteq$ and
   $\blacktriangleleft$ on a common leaf set (`DAG.lcaRel_eq_iff_strictLcaRel_eq`), and
   `isEncodedByRel_iff_isEncodedByStrictRel`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{lem:properties-SF-G_NEW}`, `\label{cor:relIFFsrel}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Function Relation

/-! ### 1. Foundational Cluster, LCA, and Isomorphism Lemmas -/

section Foundational
variable {V : Type*}

/-- Every cluster in a finite family $\mathfrak{C}$ containing $S$ contains an inclusion-minimal
cluster in $\mathfrak{C}$ containing $S$. -/
theorem exists_isMinimalCluster_subset {C : Finset (Finset V)} {S A : Finset V}
    (hA : A ∈ C) (hSA : S ⊆ A) :
    ∃ M, IsMinimalCluster C S M ∧ M ⊆ A := by
  classical
  obtain ⟨M, hM, hmin⟩ :=
    (C.filter (fun B ↦ S ⊆ B ∧ B ⊆ A)).exists_minimal
      ⟨A, mem_filter.mpr ⟨hA, hSA, Subset.rfl⟩⟩
  rcases mem_filter.mp hM with ⟨hMC, hSM, hMA⟩
  refine ⟨M, ⟨hMC, hSM, fun M' hM'C hSM' hM'M ↦ ?_⟩, hMA⟩
  have hM'F : M' ∈ C.filter (fun B ↦ S ⊆ B ∧ B ⊆ A) :=
    mem_filter.mpr ⟨hM'C, hSM', hM'M.trans hMA⟩
  exact Subset.antisymm hM'M (hmin hM'F hM'M)

/-- In a finite family $\mathfrak{C}$, $M$ is the unique inclusion-minimal cluster containing $S$
if and only if $M$ is the least cluster in $\mathfrak{C}$ containing $S$. -/
theorem isUniqueMinimalCluster_iff_least {C : Finset (Finset V)} {S M : Finset V} :
    IsUniqueMinimalCluster C S M ↔ M ∈ C ∧ S ⊆ M ∧ ∀ M' ∈ C, S ⊆ M' → M ⊆ M' := by
  constructor
  · rintro ⟨⟨hMC, hSM, _⟩, huniq⟩
    refine ⟨hMC, hSM, fun M' hM'C hSM' ↦ ?_⟩
    obtain ⟨M₀, hM₀, hM₀M'⟩ := exists_isMinimalCluster_subset hM'C hSM'
    rw [← huniq M₀ hM₀]
    exact hM₀M'
  · rintro ⟨hMC, hSM, hleast⟩
    refine ⟨⟨hMC, hSM, fun M' hM'C hSM' hM'M ↦ Subset.antisymm hM'M (hleast M' hM'C hSM')⟩, ?_⟩
    intro M' ⟨hM'C, hSM', hM'min⟩
    exact (hM'min M hMC hSM (hleast M' hM'C hSM')).symm

/-- Every hierarchy on $X$ is a weak hierarchy (`\label{sec:prelim}`, `\cite{Bandelt:89}`). -/
theorem IsHierarchy.isWeakHierarchy [DecidableEq V] {X : Finset V} {C : Finset (Finset V)}
    (hH : IsHierarchy X C) : IsWeakHierarchy X C := by
  refine ⟨hH.1, fun C₁ h₁ C₂ h₂ C₃ h₃ ↦ ?_⟩
  have hPair : ∀ A ∈ C, ∀ B ∈ C, (Disjoint A B) ∨ A ⊆ B ∨ B ⊆ A := fun A hA B hB ↦ by
    have hno := hH.2 A hA B hB
    rw [setsOverlap_iff, not_and_or, not_and_or, not_not, not_not, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty] at hno
    tauto
  rcases hPair C₁ h₁ C₂ h₂ with h12 | h12 | h12
  · left; rw [disjoint_iff_inter_eq_empty.mp h12, empty_inter]
  · rcases hPair C₁ h₁ C₃ h₃ with h13 | h13 | h13
    · right; left; rw [inter_right_comm, disjoint_iff_inter_eq_empty.mp h13, empty_inter]
    · left; ext x; simp only [mem_inter]; exact ⟨fun ⟨⟨hx1, hx2⟩, _⟩ ↦ ⟨hx1, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2⟩, h13 hx1⟩⟩
    · right; left; ext x; simp only [mem_inter]; exact ⟨fun ⟨⟨hx1, _⟩, hx3⟩ ↦ ⟨hx1, hx3⟩,
        fun ⟨hx1, hx3⟩ ↦ ⟨⟨hx1, h12 hx1⟩, hx3⟩⟩
  · rcases hPair C₂ h₂ C₃ h₃ with h23 | h23 | h23
    · right; right; rw [inter_assoc, disjoint_iff_inter_eq_empty.mp h23, inter_empty]
    · left; ext x; simp only [mem_inter]; exact ⟨fun ⟨⟨hx1, hx2⟩, _⟩ ↦ ⟨hx1, hx2⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨hx1, hx2⟩, h23 hx2⟩⟩
    · right; right; ext x; simp only [mem_inter]; exact ⟨fun ⟨⟨_, hx2⟩, hx3⟩ ↦ ⟨hx2, hx3⟩,
        fun ⟨hx2, hx3⟩ ↦ ⟨⟨h12 hx2, hx2⟩, hx3⟩⟩

namespace DAG

/-- Every common ancestor $w$ of $p$ in a finite DAG lies above some $\preceq_G$-minimal common
ancestor $m$ of $p$. -/
theorem exists_isSetLCA_anc {G : DAG V} {p : Finset V} {w : V}
    (hw : G.IsSetCommonAnc p w) :
    ∃ m, G.IsSetLCA p m ∧ G.Anc m w := by
  classical
  have hne : (G.V.filter (fun u ↦ G.IsSetCommonAnc p u ∧ G.Anc u w)).Nonempty :=
    ⟨w, mem_filter.mpr ⟨hw.1, hw, G.anc_refl hw.1⟩⟩
  obtain ⟨m, hm, hmin⟩ :=
    (G.V.filter (fun u ↦ G.IsSetCommonAnc p u ∧ G.Anc u w)).exists_minimalFor
      (fun u ↦ (G.V.filter (fun z ↦ G.Anc z u)).card) hne
  rcases mem_filter.mp hm with ⟨hmV, hmp, hmw⟩
  refine ⟨m, ⟨hmp, fun u hup hum ↦ ?_⟩, hmw⟩
  by_contra hne'
  have huF : u ∈ G.V.filter (fun z ↦ G.IsSetCommonAnc p z ∧ G.Anc z w) :=
    mem_filter.mpr ⟨hup.1, hup, G.anc_trans hum hmw⟩
  have hssub : G.V.filter (fun z ↦ G.Anc z u) ⊂ G.V.filter (fun z ↦ G.Anc z m) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · rcases mem_filter.mp hz with ⟨hzV, hzu⟩
      exact mem_filter.mpr ⟨hzV, G.anc_trans hzu hum⟩
    · have hm_in : m ∈ G.V.filter (fun z ↦ G.Anc z u) := by
        rw [heq]
        exact mem_filter.mpr ⟨hmV, G.anc_refl hmV⟩
      exact hne' (G.anc_antisymm hum (mem_filter.mp hm_in).2)
  exact Nat.not_lt.mpr (hmin huF (card_lt_card hssub).le) (card_lt_card hssub)

/-- In a finite DAG, $v$ is the unique least common ancestor of $p$ if and only if $v$ is the
$\preceq_G$-minimum common ancestor of $p$. -/
theorem isSetUniqueLCA_iff_least {G : DAG V} {p : Finset V} {v : V} :
    G.IsSetUniqueLCA p v ↔ G.IsSetCommonAnc p v ∧ ∀ w, G.IsSetCommonAnc p w → G.Anc v w := by
  constructor
  · rintro ⟨⟨hpv, _⟩, huniq⟩
    refine ⟨hpv, fun w hpw ↦ ?_⟩
    obtain ⟨m, hm, hmw⟩ := G.exists_isSetLCA_anc hpw
    rw [← huniq m hm]
    exact hmw
  · rintro ⟨hpv, hleast⟩
    refine ⟨⟨hpv, fun w hpw hwv ↦ G.anc_antisymm hwv (hleast w hpw)⟩, ?_⟩
    intro w ⟨hpw, hwmin⟩
    exact (hwmin v hpv (hleast w hpw)).symm

/-- In a finite DAG, $v = \mathrm{lca}_G(xy)$ is the unique least common ancestor of $x$ and $y$
if and only if $v$ is a common ancestor of $x$ and $y$ and $v \preceq_G w$ for every common
ancestor $w$ of $x$ and $y$. -/
theorem isUniqueLCA_iff_least {G : DAG V} {x y v : V} :
    G.IsUniqueLCA x y v ↔ G.IsCommonAnc x y v ∧ ∀ w, G.IsCommonAnc x y w → G.Anc v w := by
  rw [← isSetUniqueLCA_pairSet_iff, isSetUniqueLCA_iff_least]
  simp

/-- For every vertex $x \in V(G)$, $\mathrm{lca}_G(xx) = x$. -/
theorem isUniqueLCA_self {G : DAG V} {x : V} (hx : x ∈ G.V) :
    G.IsUniqueLCA x x x := by
  rw [isUniqueLCA_iff_least]
  exact ⟨⟨G.anc_refl hx, G.anc_refl hx⟩, fun _ hw ↦ hw.1⟩

/-- Every leaf of $G$ belongs to $\mathfrak{lca}_2(G)$. -/
theorem leaves_subset_lca2Verts (G : DAG V) : G.leaves ⊆ G.lca2Verts := by
  intro x hx
  exact mem_lca2Verts.mpr ⟨x, hx, x, hx, G.isUniqueLCA_self (G.leaves_subset_V hx)⟩

/-- For every DAG $G$, $\mathfrak{lca}_2(G)$ is non-empty. -/
theorem lca2Verts_nonempty (G : DAG V) : G.lca2Verts.Nonempty :=
  G.leaves_nonempty.mono G.leaves_subset_lca2Verts

/-- For every DAG $G$, $\mathfrak{C}^{\mathfrak{lca}_2}(G)$ is non-empty. -/
theorem lca2Clusters_nonempty (G : DAG V) : G.lca2Clusters.Nonempty := by
  classical
  exact G.lca2Verts_nonempty.image G.cluster

/-- Leaf-fixing isomorphism is reflexive. -/
theorem Iso.refl (G : DAG V) : G.Iso G :=
  ⟨rfl, Equiv.refl G.V, fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

/-- Leaf-fixing isomorphism is symmetric. -/
theorem Iso.symm {G H : DAG V} (h : G.Iso H) : H.Iso G := by
  rcases h with ⟨hleaves, φ, hadj, hfix⟩
  refine ⟨hleaves.symm, φ.symm, fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · have := hadj (φ.symm u) (φ.symm v)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have hxG : x.1 ∈ G.leaves := hleaves.symm ▸ hx
    have hxV : x.1 ∈ G.V := G.leaves_subset_V hxG
    have hφ : (φ ⟨x.1, hxV⟩).1 = x.1 := hfix ⟨x.1, hxV⟩ hxG
    have hφ_sub : φ ⟨x.1, hxV⟩ = x := Subtype.ext hφ
    have hsymm : φ.symm x = ⟨x.1, hxV⟩ :=
      (congrArg φ.symm hφ_sub).symm.trans (φ.symm_apply_apply ⟨x.1, hxV⟩)
    exact congrArg Subtype.val hsymm

/-- Leaf-fixing isomorphism is transitive. -/
theorem Iso.trans {G H K : DAG V} (hGH : G.Iso H) (hHK : H.Iso K) : G.Iso K := by
  rcases hGH with ⟨hleaves1, φ1, hadj1, hfix1⟩
  rcases hHK with ⟨hleaves2, φ2, hadj2, hfix2⟩
  refine ⟨hleaves1.trans hleaves2, φ1.trans φ2, fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hadj1 u v).trans (hadj2 (φ1 u) (φ1 v))
  · simp only [Equiv.trans_apply]
    have h1 : (φ1 x).1 = x.1 := hfix1 x hx
    have hxH : (φ1 x).1 ∈ H.leaves := by rw [h1, ← hleaves1]; exact hx
    exact (hfix2 (φ1 x) hxH).trans h1

/-- Every leaf-fixing isomorphism is a graph isomorphism. -/
theorem Iso.graphIso {G H : DAG V} (h : G.Iso H) : G.GraphIso H := by
  rcases h with ⟨_, φ, hadj, _⟩
  exact ⟨φ, hadj⟩

/-- A graph isomorphism $\varphi : V(G) \simeq V(H)$ preserves and reflects the ancestor order. -/
theorem anc_iff_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E)
    (u v : G.V) :
    G.Anc u.1 v.1 ↔ H.Anc (φ u).1 (φ v).1 := by
  simp only [anc_iff, u.2, v.2, (φ u).2, (φ v).2, true_and]
  constructor
  · intro h
    have hLift : ∀ a b : V, ReflTransGen (fun x y ↦ (x, y) ∈ G.E) a b →
        ∀ (ha : a ∈ G.V) (hb : b ∈ G.V),
          ReflTransGen (fun x y ↦ (x, y) ∈ H.E) (φ ⟨a, ha⟩).1 (φ ⟨b, hb⟩).1 := by
      intro a b hab
      induction hab with
      | refl => intro ha _; exact ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro ha hd
        have hc : c ∈ G.V := G.fst_mem_V hcd
        exact (ih ha hc).tail ((hadj ⟨c, hc⟩ ⟨d, hd⟩).mp hcd)
    exact hLift v.1 u.1 h v.2 u.2
  · intro h
    have hLift : ∀ a b : W, ReflTransGen (fun x y ↦ (x, y) ∈ H.E) a b →
        ∀ (ha : a ∈ H.V) (hb : b ∈ H.V),
          ReflTransGen (fun x y ↦ (x, y) ∈ G.E)
            (φ.symm ⟨a, ha⟩).1 (φ.symm ⟨b, hb⟩).1 := by
      intro a b hab
      induction hab with
      | refl => intro ha _; exact ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro ha hd
        have hc : c ∈ H.V := H.fst_mem_V hcd
        have hedge : ((φ.symm ⟨c, hc⟩).1, (φ.symm ⟨d, hd⟩).1) ∈ G.E := by
          rw [hadj]
          simpa using hcd
        exact (ih ha hc).tail hedge
    simpa using hLift (φ v).1 (φ u).1 h (φ v).2 (φ u).2

/-- A graph isomorphism $\varphi : V(G) \simeq V(H)$ preserves and reflects strict ancestry. -/
theorem strictAnc_iff_of_equiv {W : Type*} {G : DAG V} {H : DAG W} (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E)
    (u v : G.V) :
    G.StrictAnc u.1 v.1 ↔ H.StrictAnc (φ u).1 (φ v).1 := by
  rw [strictAnc_iff, strictAnc_iff, anc_iff_of_equiv φ hadj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hne heq
    exact hne (congrArg Subtype.val (φ.injective (Subtype.ext heq)))
  · intro hne heq
    exact hne (congrArg (fun z : G.V ↦ (φ z).1) (Subtype.ext heq))

/-- A leaf-fixing isomorphism preserves and reflects unique set LCAs of leaf subsets. -/
theorem isSetUniqueLCA_iff_of_equiv {G H : DAG V}
    (φ : G.V ≃ H.V)
    (hadj : ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E)
    (hfix : ∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = x.1)
    {p : Finset V} (hp : p ⊆ G.leaves) (u : G.V) :
    G.IsSetUniqueLCA p u.1 ↔ H.IsSetUniqueLCA p (φ u).1 := by
  have hCA : ∀ w : G.V, G.IsSetCommonAnc p w.1 ↔ H.IsSetCommonAnc p (φ w).1 := by
    intro w
    simp only [isSetCommonAnc_def, w.2, (φ w).2, true_and]
    refine forall₂_congr fun z hz ↦ ?_
    have hzL : z ∈ G.leaves := hp hz
    have hzV : z ∈ G.V := G.leaves_subset_V hzL
    have h1 := anc_iff_of_equiv φ hadj ⟨z, hzV⟩ w
    rwa [hfix ⟨z, hzV⟩ hzL] at h1
  rw [isSetUniqueLCA_iff_least, isSetUniqueLCA_iff_least, hCA u]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hleast w hw
    have hwV : w ∈ H.V := hw.1
    let w₀ : G.V := φ.symm ⟨w, hwV⟩
    have hφw₀ : φ w₀ = ⟨w, hwV⟩ := Equiv.apply_symm_apply φ ⟨w, hwV⟩
    have hw₀ : G.IsSetCommonAnc p w₀.1 := by
      rw [hCA w₀, hφw₀]
      exact hw
    have hanc := (anc_iff_of_equiv φ hadj u w₀).mp (hleast w₀.1 hw₀)
    rwa [hφw₀] at hanc
  · intro hleast w hw
    have hwV : w ∈ G.V := hw.1
    have hφw : H.IsSetCommonAnc p (φ ⟨w, hwV⟩).1 := (hCA ⟨w, hwV⟩).mp hw
    exact (anc_iff_of_equiv φ hadj u ⟨w, hwV⟩).mpr (hleast (φ ⟨w, hwV⟩).1 hφw)

/-- Isomorphic DAGs have identical pairwise LCA relations: $G \simeq H \implies
\trianglelefteq_G = \trianglelefteq_H$. -/
theorem Iso.lcaRel_eq {G H : DAG V} (h : G.Iso H) : G.lcaRel = H.lcaRel := by
  rcases h with ⟨hleaves, φ, hadj, hfix⟩
  ext ⟨p, q⟩
  simp only [mem_lcaRel]
  rw [← hleaves]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ ?_
  have hpL := subset_of_mem_pairs2 hp
  have hqL := subset_of_mem_pairs2 hq
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    have huV : u ∈ G.V := hu.1.1.1
    have hvV : v ∈ G.V := hv.1.1.1
    refine ⟨(φ ⟨u, huV⟩).1, (φ ⟨v, hvV⟩).1,
      (isSetUniqueLCA_iff_of_equiv φ hadj hfix hpL ⟨u, huV⟩).mp hu,
      (isSetUniqueLCA_iff_of_equiv φ hadj hfix hqL ⟨v, hvV⟩).mp hv,
      (anc_iff_of_equiv φ hadj ⟨u, huV⟩ ⟨v, hvV⟩).mp huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    have huV : u ∈ H.V := hu.1.1.1
    have hvV : v ∈ H.V := hv.1.1.1
    let u₀ := φ.symm ⟨u, huV⟩
    let v₀ := φ.symm ⟨v, hvV⟩
    have hφu : φ u₀ = ⟨u, huV⟩ := Equiv.apply_symm_apply φ ⟨u, huV⟩
    have hφv : φ v₀ = ⟨v, hvV⟩ := Equiv.apply_symm_apply φ ⟨v, hvV⟩
    refine ⟨u₀.1, v₀.1, ?_, ?_, ?_⟩
    · rw [isSetUniqueLCA_iff_of_equiv φ hadj hfix hpL u₀, hφu]
      exact hu
    · rw [isSetUniqueLCA_iff_of_equiv φ hadj hfix hqL v₀, hφv]
      exact hv
    · rw [anc_iff_of_equiv φ hadj u₀ v₀, hφu, hφv]
      exact huv

/-- Isomorphic DAGs have identical strict pairwise LCA relations: $G \simeq H \implies
\blacktriangleleft_G = \blacktriangleleft_H$. -/
theorem Iso.strictLcaRel_eq {G H : DAG V} (h : G.Iso H) : G.strictLcaRel = H.strictLcaRel := by
  rcases h with ⟨hleaves, φ, hadj, hfix⟩
  ext ⟨p, q⟩
  simp only [mem_strictLcaRel]
  rw [← hleaves]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ ?_
  have hpL := subset_of_mem_pairs2 hp
  have hqL := subset_of_mem_pairs2 hq
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    have huV : u ∈ G.V := hu.1.1.1
    have hvV : v ∈ G.V := hv.1.1.1
    refine ⟨(φ ⟨u, huV⟩).1, (φ ⟨v, hvV⟩).1,
      (isSetUniqueLCA_iff_of_equiv φ hadj hfix hpL ⟨u, huV⟩).mp hu,
      (isSetUniqueLCA_iff_of_equiv φ hadj hfix hqL ⟨v, hvV⟩).mp hv,
      (strictAnc_iff_of_equiv φ hadj ⟨u, huV⟩ ⟨v, hvV⟩).mp huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    have huV : u ∈ H.V := hu.1.1.1
    have hvV : v ∈ H.V := hv.1.1.1
    let u₀ := φ.symm ⟨u, huV⟩
    let v₀ := φ.symm ⟨v, hvV⟩
    have hφu : φ u₀ = ⟨u, huV⟩ := Equiv.apply_symm_apply φ ⟨u, huV⟩
    have hφv : φ v₀ = ⟨v, hvV⟩ := Equiv.apply_symm_apply φ ⟨v, hvV⟩
    refine ⟨u₀.1, v₀.1, ?_, ?_, ?_⟩
    · rw [isSetUniqueLCA_iff_of_equiv φ hadj hfix hpL u₀, hφu]
      exact hu
    · rw [isSetUniqueLCA_iff_of_equiv φ hadj hfix hqL v₀, hφv]
      exact hv
    · rw [strictAnc_iff_of_equiv φ hadj u₀ v₀, hφu, hφv]
      exact huv

/-- Isomorphic DAGs have identical triple LCA relations: $G \simeq H \implies
\trianglelefteq_G^3 = \trianglelefteq_H^3$. -/
theorem Iso.lcaRel3_eq {G H : DAG V} (h : G.Iso H) : G.lcaRel3 = H.lcaRel3 := by
  ext ⟨p, q⟩
  simp only [mem_lcaRel3, h.lcaRel_eq, h.1]

/-- Isomorphic DAGs have identical strict triple LCA relations: $G \simeq H \implies
\blacktriangleleft_G^3 = \blacktriangleleft_H^3$. -/
theorem Iso.strictLcaRel3_eq {G H : DAG V} (h : G.Iso H) : G.strictLcaRel3 = H.strictLcaRel3 := by
  ext ⟨p, q⟩
  simp only [mem_strictLcaRel3, h.strictLcaRel_eq, h.1]

/-- If $G$ is regular, then $G \approx \mathscr{H}(\mathfrak{C}(G), \subseteq)$ via
$v \mapsto \mathtt{C}_G(v)$. -/
theorem IsRegular.graphIso_clusterHasseDAG {G : DAG V} (h : G.IsRegular) :
    G.GraphIso G.clusterHasseDAG := by
  have hbij : Function.Bijective (fun u : G.V ↦
      (⟨G.cluster u.1, mem_clusters.mpr ⟨u.1, u.2, rfl⟩⟩ : G.clusterHasseDAG.V)) := by
    refine ⟨fun u v huv ↦ Subtype.ext (h.1 u.1 u.2 v.1 v.2 (Subtype.ext_iff.mp huv)), ?_⟩
    rintro ⟨C, hC⟩
    rcases mem_clusters.mp hC with ⟨u, huV, rfl⟩
    exact ⟨⟨u, huV⟩, rfl⟩
  refine ⟨Equiv.ofBijective _ hbij, fun u v ↦ ?_⟩
  exact h.2 u.1 u.2 v.1 v.2

@[simp]
theorem ominus_empty (G : DAG V) : G.ominus ∅ = G := by
  classical
  rcases G.v_nonempty with ⟨x₀, hx₀⟩
  have hne : ∃ x ∈ G.V, x ∉ (∅ : Finset V) := ⟨x₀, hx₀, notMem_empty x₀⟩
  ext x
  · rw [ominus_V_of_nonempty hne, sdiff_empty]
  · rw [ominus_E_of_nonempty hne, mem_ominusArcs]
    simp only [notMem_empty, not_false_eq_true, and_true]
    refine ⟨fun ⟨_, _, hw⟩ ↦ ?_, fun h ↦ ⟨G.fst_mem_V h, G.snd_mem_V h, InternalWalkIn.edge h⟩⟩
    cases hw with
    | edge h => exact h
    | cons _ hw _ => exact (notMem_empty _ hw).elim

/-! ### 2. Shortcut Removal, Regular DAGs, and the $\ominus$-Operator -/

private lemma strictAnc_shortcutFree_of_strictAnc (G : DAG V) :
    ∀ n : ℕ, ∀ {u v : V},
      (by classical exact (G.V.filter (fun z ↦ G.StrictAnc u z ∧ G.StrictAnc z v)).card) ≤ n →
      G.StrictAnc u v → G.shortcutFree.StrictAnc u v
  | 0, u, v, hcard, huv => by
    classical
    have hempty : G.V.filter (fun z ↦ G.StrictAnc u z ∧ G.StrictAnc z v) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hno : ∀ z ∈ G.V, ¬ (G.StrictAnc u z ∧ G.StrictAnc z v) := by
      intro z hz h
      have : z ∈ (∅ : Finset V) := hempty ▸ mem_filter.mpr ⟨hz, h⟩
      exact notMem_empty z this
    have hedge : (v, u) ∈ G.E := by
      rcases (strictAnc_iff_transGen.mp huv) with ⟨huV, hvV, htr⟩
      rcases TransGen.head'_iff.mp htr with ⟨w, hvw, hwu⟩
      rcases reflTransGen_iff_eq_or_transGen.mp hwu with rfl | hwu'
      · exact hvw
      · have huw : G.StrictAnc u w :=
          strictAnc_iff_transGen.mpr ⟨huV, G.snd_mem_V hvw, hwu'⟩
        have hwv : G.StrictAnc w v := G.strictAnc_of_mem_E hvw
        exact (hno w (G.snd_mem_V hvw) ⟨huw, hwv⟩).elim
    have hns : ¬ G.IsShortcut v u := fun ⟨_, z, hzV, h1, h2⟩ ↦ hno z hzV ⟨h1, h2⟩
    exact G.shortcutFree.strictAnc_of_mem_E (mem_shortcutFree_E.mpr ⟨hedge, hns⟩)
  | n + 1, u, v, hcard, huv => by
    classical
    by_cases hne : (G.V.filter (fun z ↦ G.StrictAnc u z ∧ G.StrictAnc z v)).Nonempty
    · rcases hne with ⟨z, hz⟩
      rcases mem_filter.mp hz with ⟨hzV, huz, hzv⟩
      have hssub1 :
          G.V.filter (fun w ↦ G.StrictAnc u w ∧ G.StrictAnc w z) ⊂
            G.V.filter (fun w ↦ G.StrictAnc u w ∧ G.StrictAnc w v) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
        · rcases mem_filter.mp hw with ⟨hwV, huw, hwz⟩
          exact mem_filter.mpr ⟨hwV, huw, G.strictAnc_trans hwz hzv⟩
        · have hz_in : z ∈ G.V.filter (fun w ↦ G.StrictAnc u w ∧ G.StrictAnc w z) := heq ▸ hz
          exact G.strictAnc_irrefl z (mem_filter.mp hz_in).2.2
      have hssub2 :
          G.V.filter (fun w ↦ G.StrictAnc z w ∧ G.StrictAnc w v) ⊂
            G.V.filter (fun w ↦ G.StrictAnc u w ∧ G.StrictAnc w v) := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
        · rcases mem_filter.mp hw with ⟨hwV, hzw, hwv⟩
          exact mem_filter.mpr ⟨hwV, G.strictAnc_trans huz hzw, hwv⟩
        · have hz_in : z ∈ G.V.filter (fun w ↦ G.StrictAnc z w ∧ G.StrictAnc w v) := heq ▸ hz
          exact G.strictAnc_irrefl z (mem_filter.mp hz_in).2.1
      have hle1 : (G.V.filter (fun w ↦ G.StrictAnc u w ∧ G.StrictAnc w z)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hssub1) hcard)
      have hle2 : (G.V.filter (fun w ↦ G.StrictAnc z w ∧ G.StrictAnc w v)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card hssub2) hcard)
      exact G.shortcutFree.strictAnc_trans
        (strictAnc_shortcutFree_of_strictAnc G n hle1 huz)
        (strictAnc_shortcutFree_of_strictAnc G n hle2 hzv)
    · rw [not_nonempty_iff_eq_empty] at hne
      have h0 : (G.V.filter (fun z ↦ G.StrictAnc u z ∧ G.StrictAnc z v)).card ≤ 0 := by
        rw [hne, card_empty]
      exact strictAnc_shortcutFree_of_strictAnc G 0 h0 huv

/-- Shortcut removal preserves and reflects the strict ancestor relation. -/
@[simp]
theorem strictAnc_shortcutFree_iff (G : DAG V) {u v : V} :
    G.shortcutFree.StrictAnc u v ↔ G.StrictAnc u v := by
  constructor
  · intro h
    rcases strictAnc_iff_transGen.mp h with ⟨huV, hvV, htr⟩
    refine strictAnc_iff_transGen.mpr ⟨huV, hvV, ?_⟩
    clear h huV hvV
    induction htr with
    | single hab => exact TransGen.single (mem_shortcutFree_E.mp hab).1
    | tail _ hbc ih => exact TransGen.tail ih (mem_shortcutFree_E.mp hbc).1
  · intro h
    exact strictAnc_shortcutFree_of_strictAnc G _ le_rfl h

/-- Shortcut removal preserves and reflects the ancestor relation:
$u \preceq_{G^-} v \iff u \preceq_G v$. -/
@[simp]
theorem anc_shortcutFree_iff (G : DAG V) {u v : V} :
    G.shortcutFree.Anc u v ↔ G.Anc u v := by
  by_cases huv : u = v
  · subst huv
    by_cases hu : u ∈ G.V
    · exact ⟨fun _ ↦ G.anc_refl hu, fun _ ↦ G.shortcutFree.anc_refl hu⟩
    · exact ⟨fun h ↦ (hu h.1).elim, fun h ↦ (hu h.1).elim⟩
  · have h1 : G.shortcutFree.Anc u v ↔ G.shortcutFree.StrictAnc u v :=
      ⟨fun h ↦ ⟨h, huv⟩, fun h ↦ h.1⟩
    have h2 : G.Anc u v ↔ G.StrictAnc u v :=
      ⟨fun h ↦ ⟨h, huv⟩, fun h ↦ h.1⟩
    rw [h1, h2, strictAnc_shortcutFree_iff]

/-- The shortcut-free reduction $G^-$ is shortcut-free. -/
theorem shortcutFree_isShortcutFree (G : DAG V) : G.shortcutFree.IsShortcutFree := by
  intro u w ⟨he, z, hzV, hwz, hzu⟩
  rcases mem_shortcutFree_E.mp he with ⟨heG, hns⟩
  rw [strictAnc_shortcutFree_iff] at hwz hzu
  exact hns ⟨heG, z, hzV, hwz, hzu⟩

/-- Shortcut removal preserves the leaf set: $\mathrm{leaves}(G^-) = \mathrm{leaves}(G)$. -/
@[simp]
theorem shortcutFree_leaves (G : DAG V) : G.shortcutFree.leaves = G.leaves := by
  ext v
  by_cases hv : v ∈ G.V
  · rw [G.shortcutFree.isLeaf_iff_forall_anc_eq hv, G.isLeaf_iff_forall_anc_eq hv]
    simp
  · refine ⟨fun h ↦ (hv (G.shortcutFree.leaves_subset_V h)).elim,
      fun h ↦ (hv (G.leaves_subset_V h)).elim⟩

/-- Shortcut removal preserves every vertex cluster: $\mathtt{C}_{G^-}(v) = \mathtt{C}_G(v)$. -/
@[simp]
theorem shortcutFree_cluster (G : DAG V) (v : V) : G.shortcutFree.cluster v = G.cluster v := by
  ext x
  simp

/-- Shortcut removal preserves the cluster system: $\mathfrak{C}(G^-) = \mathfrak{C}(G)$. -/
@[simp]
theorem shortcutFree_clusters (G : DAG V) : G.shortcutFree.clusters = G.clusters := by
  ext C
  simp

/-- Shortcut removal preserves unique set LCAs. -/
@[simp]
theorem isSetUniqueLCA_shortcutFree_iff (G : DAG V) {p : Finset V} {v : V} :
    G.shortcutFree.IsSetUniqueLCA p v ↔ G.IsSetUniqueLCA p v := by
  simp [isSetUniqueLCA_iff_least, isSetCommonAnc_def]

/-- Shortcut removal preserves unique pairwise LCAs. -/
@[simp]
theorem isUniqueLCA_shortcutFree_iff (G : DAG V) {x y v : V} :
    G.shortcutFree.IsUniqueLCA x y v ↔ G.IsUniqueLCA x y v := by
  simp [isUniqueLCA_iff_least, isCommonAnc_def]

/-- Shortcut removal preserves $\mathfrak{lca}_2(G)$. -/
@[simp]
theorem shortcutFree_lca2Verts (G : DAG V) : G.shortcutFree.lca2Verts = G.lca2Verts := by
  ext v
  simp

/-- Shortcut removal preserves $\trianglelefteq_G$. -/
@[simp]
theorem shortcutFree_lcaRel (G : DAG V) : G.shortcutFree.lcaRel = G.lcaRel := by
  ext ⟨p, q⟩
  simp

/-- A DAG $G$ is shortcut-free if and only if $G^- = G$. -/
theorem shortcutFree_eq_self_iff (G : DAG V) : G.shortcutFree = G ↔ G.IsShortcutFree := by
  refine ⟨fun h ↦ h ▸ G.shortcutFree_isShortcutFree, fun h ↦ ?_⟩
  ext x
  · rfl
  · rw [mem_shortcutFree_E]
    exact and_iff_left (h x.1 x.2)

/-- For any DAG $G$ on $X$, $G^-$ is a shortcut-free DAG on $X$ with $V(G) = V(G^-)$ and
$u \preceq_G v \iff u \preceq_{G^-} v$ for all $u, v \in V(G)$. -/
theorem properties_shortcutFree {G : DAG V} {X : Finset V} (hG : G.IsOn X) :
    G.shortcutFree.IsShortcutFree ∧ G.shortcutFree.IsOn X ∧ G.V = G.shortcutFree.V ∧
      ∀ u ∈ G.V, ∀ v ∈ G.V, (G.Anc u v ↔ G.shortcutFree.Anc u v) :=
  ⟨G.shortcutFree_isShortcutFree, by simpa [isOn_def] using hG, rfl,
    fun _ _ _ _ ↦ G.anc_shortcutFree_iff.symm⟩

/-- The Hasse diagram $\mathscr{H}(\mathfrak{C}, \subseteq)$ of any non-empty set system is
shortcut-free. -/
theorem subsetHasseDAG_isShortcutFree (C : Finset (Finset V)) (hC : C.Nonempty) :
    (subsetHasseDAG C hC).IsShortcutFree := by
  have hSub : ∀ A B : Finset V, (subsetHasseDAG C hC).StrictAnc B A → B ⊂ A := by
    intro A B h
    rcases strictAnc_iff_transGen.mp h with ⟨hAV, hBV, htr⟩
    clear h hAV hBV
    induction htr with
    | single hAB => exact (mem_subsetHasseArcs.mp hAB).2.2.1
    | tail _ hBC ih => exact (mem_subsetHasseArcs.mp hBC).2.2.1.trans ih
  intro A B ⟨he, D, hDC, hBD, hDA⟩
  rcases mem_subsetHasseArcs.mp he with ⟨_, _, _, hmin⟩
  have hBD' : B ⊂ D := hSub D B hBD
  have hDA' : D ⊂ A := hSub A D hDA
  rcases hmin D hDC hBD'.subset hDA'.subset with rfl | rfl
  · exact hDA'.ne rfl
  · exact hBD'.ne rfl

/-- In a regular DAG $G$, $u \preceq_G v \iff \mathtt{C}_G(u) \subseteq \mathtt{C}_G(v)$ for all
$u, v \in V(G)$. -/
theorem IsRegular.anc_iff_cluster_subset {G : DAG V} (hreg : G.IsRegular)
    {u v : V} (hu : u ∈ G.V) (hv : v ∈ G.V) :
    G.Anc u v ↔ G.cluster u ⊆ G.cluster v := by
  refine ⟨G.cluster_mono, fun hsub ↦ ?_⟩
  classical
  have hne : (G.V.filter (fun w ↦ G.cluster u ⊆ G.cluster w ∧ G.Anc w v)).Nonempty :=
    ⟨v, mem_filter.mpr ⟨hv, hsub, G.anc_refl hv⟩⟩
  obtain ⟨w, hw, hmin⟩ :=
    (G.V.filter (fun w ↦ G.cluster u ⊆ G.cluster w ∧ G.Anc w v)).exists_minimalFor
      (fun w ↦ (G.cluster w).card) hne
  rcases mem_filter.mp hw with ⟨hwV, huw, hwv⟩
  by_cases heq : G.cluster u = G.cluster w
  · rw [hreg.1 u hu w hwV heq]
    exact hwv
  · have hssub : G.cluster u ⊂ G.cluster w := ssubset_of_subset_of_ne huw heq
    by_cases hD : (G.clusters.filter (fun D ↦ G.cluster u ⊂ D ∧ D ⊂ G.cluster w)).Nonempty
    · obtain ⟨D, hDF, hDmax⟩ :=
        (G.clusters.filter (fun D ↦ G.cluster u ⊂ D ∧ D ⊂ G.cluster w)).exists_maximal hD
      rcases mem_filter.mp hDF with ⟨hDC, huD, hDw⟩
      rcases mem_clusters.mp hDC with ⟨z, hzV, rfl⟩
      have harc : (G.cluster w, G.cluster z) ∈ subsetHasseArcs G.clusters := by
        rw [mem_subsetHasseArcs]
        refine ⟨mem_clusters.mpr ⟨w, hwV, rfl⟩, mem_clusters.mpr ⟨z, hzV, rfl⟩, hDw, ?_⟩
        intro E hEC hzE hEw
        by_cases hEz : E = G.cluster z
        · exact Or.inr hEz
        · by_cases hEw' : E = G.cluster w
          · exact Or.inl hEw'
          · have hzE' : G.cluster z ⊂ E := ssubset_of_subset_of_ne hzE (Ne.symm hEz)
            have hEw'' : E ⊂ G.cluster w := ssubset_of_subset_of_ne hEw hEw'
            have hEF : E ∈ G.clusters.filter (fun D ↦ G.cluster u ⊂ D ∧ D ⊂ G.cluster w) :=
              mem_filter.mpr ⟨hEC, huD.trans hzE', hEw''⟩
            exact (hzE'.not_subset (hDmax hEF hzE'.subset)).elim
      have hwzE : (w, z) ∈ G.E := (hreg.2 w hwV z hzV).mpr harc
      have hzF : z ∈ G.V.filter (fun a ↦ G.cluster u ⊆ G.cluster a ∧ G.Anc a v) :=
        mem_filter.mpr ⟨hzV, huD.subset, G.anc_trans (G.anc_of_mem_E hwzE) hwv⟩
      exact (Nat.not_lt.mpr (hmin hzF (card_lt_card hDw).le) (card_lt_card hDw)).elim
    · rw [not_nonempty_iff_eq_empty] at hD
      have harc : (G.cluster w, G.cluster u) ∈ subsetHasseArcs G.clusters := by
        rw [mem_subsetHasseArcs]
        refine ⟨mem_clusters.mpr ⟨w, hwV, rfl⟩, mem_clusters.mpr ⟨u, hu, rfl⟩, hssub, ?_⟩
        intro E hEC huE hEw
        by_cases hEu : E = G.cluster u
        · exact Or.inr hEu
        · by_cases hEw' : E = G.cluster w
          · exact Or.inl hEw'
          · have hEF : E ∈ G.clusters.filter (fun D ↦ G.cluster u ⊂ D ∧ D ⊂ G.cluster w) :=
              mem_filter.mpr ⟨hEC, ssubset_of_subset_of_ne huE (Ne.symm hEu),
                ssubset_of_subset_of_ne hEw hEw'⟩
            rw [hD] at hEF
            exact (notMem_empty E hEF).elim
      have hwuE : (w, u) ∈ G.E := (hreg.2 w hwV u hu).mpr harc
      exact G.anc_trans (G.anc_of_mem_E hwuE) hwv

/-- Every regular DAG is shortcut-free. -/
theorem IsRegular.isShortcutFree {G : DAG V} (hreg : G.IsRegular) : G.IsShortcutFree := by
  intro u w ⟨he, z, hzV, hwz, hzu⟩
  have huV : u ∈ G.V := G.fst_mem_V he
  have hwV : w ∈ G.V := G.snd_mem_V he
  have harc := (hreg.2 u huV w hwV).mp he
  rcases mem_subsetHasseArcs.mp harc with ⟨_, _, _, hmin⟩
  have h1 : G.cluster w ⊆ G.cluster z := G.cluster_mono hwz.1
  have h2 : G.cluster z ⊆ G.cluster u := G.cluster_mono hzu.1
  rcases hmin (G.cluster z) (mem_clusters.mpr ⟨z, hzV, rfl⟩) h1 h2 with hzuC | hwzC
  · exact hzu.2 (hreg.1 z hzV u huV hzuC)
  · exact hwz.2 (hreg.1 z hzV w hwV hwzC).symm

/-- If $G$ and $H$ are regular DAGs such that $\mathfrak{C}(G) = \mathfrak{C}(H)$, then $G
\simeq H$. -/
theorem iso_of_isRegular_of_clusters_eq {G H : DAG V}
    (hG : G.IsRegular) (hH : H.IsRegular) (hC : G.clusters = H.clusters) :
    G.Iso H := by
  have hleaves : G.leaves = H.leaves := by
    ext x
    constructor
    · intro hx
      have hxC : ({x} : Finset V) ∈ H.clusters := by
        rw [← hC, mem_clusters]
        exact ⟨x, G.leaves_subset_V hx, G.cluster_leaf hx⟩
      rcases mem_clusters.mp hxC with ⟨w, _, hw⟩
      have : x ∈ H.cluster w := hw ▸ mem_singleton_self x
      exact (H.cluster_subset_leaves w) this
    · intro hx
      have hxC : ({x} : Finset V) ∈ G.clusters := by
        rw [hC, mem_clusters]
        exact ⟨x, H.leaves_subset_V hx, H.cluster_leaf hx⟩
      rcases mem_clusters.mp hxC with ⟨w, _, hw⟩
      have : x ∈ G.cluster w := hw ▸ mem_singleton_self x
      exact (G.cluster_subset_leaves w) this
  have hex : ∀ u : G.V, ∃ w : H.V, H.cluster w.1 = G.cluster u.1 := by
    intro u
    have hmem : G.cluster u.1 ∈ H.clusters := hC ▸ mem_clusters.mpr ⟨u.1, u.2, rfl⟩
    rcases mem_clusters.mp hmem with ⟨w, hwV, hw⟩
    exact ⟨⟨w, hwV⟩, hw⟩
  let f : G.V → H.V := fun u ↦ (hex u).choose
  have hf : ∀ u : G.V, H.cluster (f u).1 = G.cluster u.1 := fun u ↦ (hex u).choose_spec
  have hbij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
    · have h1 : G.cluster u.1 = G.cluster v.1 := by
        rw [← hf u, ← hf v, huv]
      exact Subtype.ext (hG.1 u.1 u.2 v.1 v.2 h1)
    · have hmem : H.cluster w.1 ∈ G.clusters := hC.symm ▸ mem_clusters.mpr ⟨w.1, w.2, rfl⟩
      rcases mem_clusters.mp hmem with ⟨u, huV, hu⟩
      refine ⟨⟨u, huV⟩, Subtype.ext (hH.1 (f ⟨u, huV⟩).1 (f ⟨u, huV⟩).2 w.1 w.2 ?_)⟩
      rw [hf ⟨u, huV⟩, hu]
  refine ⟨hleaves, Equiv.ofBijective f hbij, fun u v ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Equiv.ofBijective_apply]
    rw [hG.2 u.1 u.2 v.1 v.2, hH.2 (f u).1 (f u).2 (f v).1 (f v).2, hf u, hf v, hC]
  · simp only [Equiv.ofBijective_apply]
    have hxH : x.1 ∈ H.leaves := hleaves ▸ hx
    have h1 : H.cluster (f x).1 = H.cluster x.1 := by
      rw [hf x, G.cluster_leaf hx, H.cluster_leaf hxH]
    exact hH.1 (f x).1 (f x).2 x.1 (H.leaves_subset_V hxH) h1

private lemma ominus_anc_aux (G : DAG V) (W : Finset V) (hne : ∃ x ∈ G.V, x ∉ W)
    {u : V} (hu : u ∈ G.V) (huW : u ∉ W) :
    ∀ {v : V}, v ∈ G.V → ReflTransGen (fun a b ↦ (a, b) ∈ G.E) v u →
      (v ∉ W → (G.ominus W).Anc u v) ∧
      (∀ p, (p, v) ∈ G.E → ∃ w ∈ G.V, w ∉ W ∧ G.InternalWalkIn W p w ∧ (G.ominus W).Anc u w) := by
  have hE : (G.ominus W).E = G.ominusArcs W := ominus_E_of_nonempty hne
  have huO : u ∈ (G.ominus W).V := (mem_ominus_V_of_nonempty hne).mpr ⟨hu, huW⟩
  intro v hv hpath
  induction hpath using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fun _ ↦ (G.ominus W).anc_refl huO, fun p hp ↦ ?_⟩
    exact ⟨u, hu, huW, InternalWalkIn.edge hp, (G.ominus W).anc_refl huO⟩
  | @head a b hab _ ih =>
    have hb : b ∈ G.V := G.snd_mem_V hab
    rcases ih hb with ⟨_, ih2⟩
    rcases ih2 a hab with ⟨w, hwV, hwW, haw, huw⟩
    have haV : a ∈ G.V := G.fst_mem_V hab
    have h1 : a ∉ W → (G.ominus W).Anc u a := by
      intro haW
      have harc : (a, w) ∈ (G.ominus W).E := by
        rw [hE, mem_ominusArcs]
        exact ⟨⟨haV, haW⟩, ⟨hwV, hwW⟩, haw⟩
      exact (G.ominus W).anc_trans huw ((G.ominus W).anc_of_mem_E harc)
    refine ⟨h1, fun p hpa ↦ ?_⟩
    by_cases haW : a ∈ W
    · exact ⟨w, hwV, hwW, InternalWalkIn.cons hpa haW haw, huw⟩
    · exact ⟨a, haV, haW, InternalWalkIn.edge hpa, h1 haW⟩

/-- If $W \subseteq V(G)$ and $V(G) \setminus W \neq \emptyset$, then for all
$u, v \in V(G) \setminus W$, $u \preceq_G v \iff u \preceq_{G \ominus W} v$. -/
theorem ominus_anc_iff {G : DAG V} {W : Finset V} (hne : ∃ x ∈ G.V, x ∉ W)
    {u v : V} (hu : u ∈ G.V) (huW : u ∉ W) (hv : v ∈ G.V) (hvW : v ∉ W) :
    G.Anc u v ↔ (G.ominus W).Anc u v := by
  have hE : (G.ominus W).E = G.ominusArcs W := ominus_E_of_nonempty hne
  constructor
  · intro h
    exact (ominus_anc_aux G W hne hu huW hv h.2.2).1 hvW
  · intro h
    refine ⟨hu, hv, ?_⟩
    have hSub : ∀ a b, ReflTransGen (fun x y ↦ (x, y) ∈ (G.ominus W).E) a b →
        ReflTransGen (fun x y ↦ (x, y) ∈ G.E) a b := by
      intro a b hab
      induction hab with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih =>
        rw [hE] at hbc
        exact ih.trans (mem_ominusArcs.mp hbc).2.2.to_transGen.to_reflTransGen
    exact hSub v u h.2.2

/-- If $W \subseteq V(G) \setminus \mathrm{leaves}(G)$, then there exists a vertex in
$V(G) \setminus W$. -/
theorem exists_mem_V_notMem_of_disjoint_leaves {G : DAG V} {W : Finset V}
    (hW : ∀ x ∈ G.leaves, x ∉ W) : ∃ x ∈ G.V, x ∉ W := by
  rcases G.leaves_nonempty with ⟨x, hx⟩
  exact ⟨x, G.leaves_subset_V hx, hW x hx⟩

/-- Removing non-leaf vertices $W$ preserves the leaf set:
$\mathrm{leaves}(G \ominus W) = \mathrm{leaves}(G)$. -/
theorem ominus_leaves {G : DAG V} {W : Finset V} (hW : ∀ x ∈ G.leaves, x ∉ W) :
    (G.ominus W).leaves = G.leaves := by
  have hne := G.exists_mem_V_notMem_of_disjoint_leaves hW
  ext v
  constructor
  · intro hvL
    have hvO : v ∈ (G.ominus W).V := (G.ominus W).leaves_subset_V hvL
    rcases (mem_ominus_V_of_nonempty hne).mp hvO with ⟨hvV, hvW⟩
    rcases G.exists_leaf_anc hvV with ⟨x, hxL, hxv⟩
    have hxV : x ∈ G.V := G.leaves_subset_V hxL
    have hxW : x ∉ W := hW x hxL
    have hxvO : (G.ominus W).Anc x v := (G.ominus_anc_iff hne hxV hxW hvV hvW).mp hxv
    have hxv_eq : x = v := (G.ominus W).anc_leaf_eq hvL hxvO
    exact hxv_eq ▸ hxL
  · intro hvL
    have hvV : v ∈ G.V := G.leaves_subset_V hvL
    have hvW : v ∉ W := hW v hvL
    have hvO : v ∈ (G.ominus W).V := (mem_ominus_V_of_nonempty hne).mpr ⟨hvV, hvW⟩
    rw [(G.ominus W).isLeaf_iff_forall_anc_eq hvO]
    intro u huvO
    have huO : u ∈ (G.ominus W).V := huvO.1
    rcases (mem_ominus_V_of_nonempty hne).mp huO with ⟨huV, huW⟩
    have huv : G.Anc u v := (G.ominus_anc_iff hne huV huW hvV hvW).mpr huvO
    exact G.anc_leaf_eq hvL huv

/-- Removing non-leaf vertices $W$ preserves the cluster of every remaining vertex
$u \in V(G) \setminus W$: $\mathtt{C}_{G \ominus W}(u) = \mathtt{C}_G(u)$. -/
theorem ominus_cluster {G : DAG V} {W : Finset V} (hW : ∀ x ∈ G.leaves, x ∉ W)
    {u : V} (hu : u ∈ G.V) (huW : u ∉ W) :
    (G.ominus W).cluster u = G.cluster u := by
  have hne := G.exists_mem_V_notMem_of_disjoint_leaves hW
  ext x
  rw [mem_cluster, mem_cluster, G.ominus_leaves hW]
  refine and_congr_right fun hxL ↦ ?_
  exact (G.ominus_anc_iff hne (G.leaves_subset_V hxL) (hW x hxL) hu huW).symm

/-- Let $G$ be a DAG on $X$ and $W \subseteq V(G) \setminus X$. Then $G \ominus W$ is a DAG on $X$
with $V(G \ominus W) = V(G) \setminus W$ satisfying $u \preceq_G v \iff u \preceq_{G \ominus W} v$
and $\mathtt{C}_G(u) = \mathtt{C}_{G \ominus W}(u)$ for all $u, v \in V(G \ominus W)$. -/
theorem ominus_basics [DecidableEq V] {G : DAG V} {X W : Finset V}
    (hG : G.IsOn X) (hW : W ⊆ G.V \ X) :
    (G.ominus W).IsOn X ∧ (G.ominus W).V = G.V \ W ∧
      (∀ u ∈ (G.ominus W).V, ∀ v ∈ (G.ominus W).V, (G.Anc u v ↔ (G.ominus W).Anc u v)) ∧
      (∀ u ∈ (G.ominus W).V, G.cluster u = (G.ominus W).cluster u) := by
  have hdisj : ∀ x ∈ G.leaves, x ∉ W := by
    intro x hx hxW
    have hxX : x ∈ X := hG ▸ hx
    exact (mem_sdiff.mp (hW hxW)).2 hxX
  have hne := G.exists_mem_V_notMem_of_disjoint_leaves hdisj
  have hV : (G.ominus W).V = G.V \ W := ominus_V_of_nonempty hne
  refine ⟨by rw [isOn_def, G.ominus_leaves hdisj, hG], hV, ?_, ?_⟩
  · intro u hu v hv
    rcases mem_sdiff.mp (hV ▸ hu) with ⟨huV, huW⟩
    rcases mem_sdiff.mp (hV ▸ hv) with ⟨hvV, hvW⟩
    exact G.ominus_anc_iff hne huV huW hvV hvW
  · intro u hu
    rcases mem_sdiff.mp (hV ▸ hu) with ⟨huV, huW⟩
    exact (G.ominus_cluster hdisj huV huW).symm

/-- For a single vertex $v$ with $V(G) \setminus \{v\} \neq \emptyset$,
$G \ominus \{v\} = G \ominus v$. -/
theorem ominus_singleton [DecidableEq V] (G : DAG V) {v : V}
    (hne : (G.V.erase v).Nonempty) :
    G.ominus {v} = G.ominusVert v hne := by
  have hx₀' : ∃ x ∈ G.V, x ∉ ({v} : Finset V) :=
    let ⟨x₀, hx₀⟩ := hne
    ⟨x₀, (mem_erase.mp hx₀).2, by simp [(mem_erase.mp hx₀).1]⟩
  have hV1 : (G.ominusVert v hne).V = G.V.erase v := rfl
  ext a
  · rw [ominus_V_of_nonempty hx₀', hV1, sdiff_singleton_eq_erase]
  · rw [ominus_E_of_nonempty hx₀', mem_ominusArcs]
    change _ ↔ (a.1, a.2) ∈ G.ominusVertArcs v
    rw [mem_ominusVertArcs]
    constructor
    · rintro ⟨⟨ha1V, ha1v⟩, ⟨ha2V, ha2v⟩, hw⟩
      refine ⟨ha1V, by simpa using ha1v, ha2V, by simpa using ha2v, ?_⟩
      cases hw with
      | edge h => exact Or.inl h
      | @cons _ w _ h1 hw hwq =>
        have hw_eq : w = v := mem_singleton.mp hw
        rw [hw_eq] at h1 hwq
        cases hwq with
        | edge h2 => exact Or.inr ⟨h1, h2⟩
        | @cons _ w' _ h2 hw' _ =>
          have hw'_eq : w' = v := mem_singleton.mp hw'
          rw [hw'_eq] at h2
          exact (G.not_mem_E_self v h2).elim
    · rintro ⟨ha1V, ha1v, ha2V, ha2v, h | ⟨h1, h2⟩⟩
      · exact ⟨⟨ha1V, by simpa using ha1v⟩, ⟨ha2V, by simpa using ha2v⟩, InternalWalkIn.edge h⟩
      · exact ⟨⟨ha1V, by simpa using ha1v⟩, ⟨ha2V, by simpa using ha2v⟩,
          InternalWalkIn.cons h1 (mem_singleton_self v) (InternalWalkIn.edge h2)⟩

/-- Commutativity of single-vertex $\ominus$:
$(G \ominus v) \ominus w = (G \ominus w) \ominus v$. -/
theorem ominusVert_comm [DecidableEq V] (G : DAG V) {v w : V}
    (hv_ne : (G.V.erase v).Nonempty) (hw_ne : (G.V.erase w).Nonempty)
    (hvw_ne : ((G.V.erase v).erase w).Nonempty) (hwv_ne : ((G.V.erase w).erase v).Nonempty) :
    (G.ominusVert v hv_ne).ominusVert w hvw_ne =
      (G.ominusVert w hw_ne).ominusVert v hwv_ne := by
  by_cases hvw : v = w
  · subst hvw
    rfl
  · have hstep : ∀ {v₁ w₁ : V}, v₁ ≠ w₁ →
        ∀ (hv₁ : (G.V.erase v₁).Nonempty) (hw₁ : (G.V.erase w₁).Nonempty),
        ∀ {x y : V}, (x, y) ∈ (G.ominusVert v₁ hv₁).ominusVertArcs w₁ →
          (x, y) ∈ (G.ominusVert w₁ hw₁).ominusVertArcs v₁ := by
      intro v₁ w₁ hne₁ hv₁ hw₁ x y hxy
      rw [mem_ominusVertArcs] at hxy ⊢
      rcases hxy with ⟨hxR, hxw, hyR, hyw, harc⟩
      have hxV : x ∈ G.V := (mem_erase.mp hxR).2
      have hxv : x ≠ v₁ := (mem_erase.mp hxR).1
      have hyV : y ∈ G.V := (mem_erase.mp hyR).2
      have hyv : y ≠ v₁ := (mem_erase.mp hyR).1
      have hxW : x ∈ (G.ominusVert w₁ hw₁).V := mem_erase.mpr ⟨hxw, hxV⟩
      have hyW : y ∈ (G.ominusVert w₁ hw₁).V := mem_erase.mpr ⟨hyw, hyV⟩
      refine ⟨hxW, hxv, hyW, hyv, ?_⟩
      rcases harc with hxy1 | ⟨hxw1, hwy1⟩
      · change (x, y) ∈ G.ominusVertArcs v₁ at hxy1
        rw [mem_ominusVertArcs] at hxy1
        rcases hxy1.2.2.2.2 with hE | ⟨hxvE, hvyE⟩
        · exact Or.inl (mem_ominusVertArcs.mpr ⟨hxV, hxw, hyV, hyw, Or.inl hE⟩)
        · have hvW : v₁ ∈ G.V := G.snd_mem_V hxvE
          refine Or.inr
            ⟨mem_ominusVertArcs.mpr ⟨hxV, hxw, hvW, hne₁, Or.inl hxvE⟩,
             mem_ominusVertArcs.mpr ⟨hvW, hne₁, hyV, hyw, Or.inl hvyE⟩⟩
      · change (x, w₁) ∈ G.ominusVertArcs v₁ at hxw1
        change (w₁, y) ∈ G.ominusVertArcs v₁ at hwy1
        rw [mem_ominusVertArcs] at hxw1 hwy1
        rcases hxw1 with ⟨_, _, hwV, hwv, hxw_case⟩
        rcases hwy1 with ⟨_, _, _, _, hwy_case⟩
        rcases hxw_case with hxwE | ⟨hxvE, hvwE⟩
        · rcases hwy_case with hwyE | ⟨hwvE, hvyE⟩
          · exact Or.inl (mem_ominusVertArcs.mpr ⟨hxV, hxw, hyV, hyw, Or.inr ⟨hxwE, hwyE⟩⟩)
          · have hvV : v₁ ∈ G.V := G.snd_mem_V hwvE
            refine Or.inr
              ⟨mem_ominusVertArcs.mpr ⟨hxV, hxw, hvV, hne₁, Or.inr ⟨hxwE, hwvE⟩⟩,
               mem_ominusVertArcs.mpr ⟨hvV, hne₁, hyV, hyw, Or.inl hvyE⟩⟩
        · rcases hwy_case with hwyE | ⟨hwvE, _⟩
          · have hvV : v₁ ∈ G.V := G.snd_mem_V hxvE
            refine Or.inr
              ⟨mem_ominusVertArcs.mpr ⟨hxV, hxw, hvV, hne₁, Or.inl hxvE⟩,
               mem_ominusVertArcs.mpr ⟨hvV, hne₁, hyV, hyw, Or.inr ⟨hvwE, hwyE⟩⟩⟩
          · exact (G.acyclic v₁ (G.snd_mem_V hxvE)
              (TransGen.tail (TransGen.single hvwE) hwvE)).elim
    ext a
    · have hV1 : ((G.ominusVert v hv_ne).ominusVert w hvw_ne).V = (G.V.erase v).erase w := rfl
      have hV2 : ((G.ominusVert w hw_ne).ominusVert v hwv_ne).V = (G.V.erase w).erase v := rfl
      rw [hV1, hV2, mem_erase, mem_erase, mem_erase, mem_erase]
      tauto
    · exact ⟨hstep hvw hv_ne hw_ne, hstep (Ne.symm hvw) hw_ne hv_ne⟩

/-- Inductive insertion step for set $\ominus$:
$G \ominus (\mathrm{insert}\, v\, W) = (G \ominus W) \ominus \{v\}$. -/
theorem ominus_insert [DecidableEq V] (G : DAG V) (W : Finset V) (v : V)
    (hne : ∃ x ∈ G.V, x ∉ insert v W) :
    G.ominus (insert v W) = (G.ominus W).ominus {v} := by
  have hneW : ∃ x ∈ G.V, x ∉ W :=
    let ⟨x, hxV, hx⟩ := hne; ⟨x, hxV, fun h ↦ hx (mem_insert_of_mem h)⟩
  have hne_s : ∃ x ∈ (G.ominus W).V, x ∉ ({v} : Finset V) := by
    rcases hne with ⟨x, hxV, hx⟩
    exact ⟨x, (mem_ominus_V_of_nonempty hneW).mpr ⟨hxV, fun h ↦ hx (mem_insert_of_mem h)⟩,
      fun h ↦ hx (mem_singleton.mp h ▸ mem_insert_self v W)⟩
  have hInv : ∀ {a b : V}, G.InternalWalkIn (insert v W) a b →
      ∀ {s : V}, s ∈ G.V → s ∉ insert v W → b ∉ insert v W →
      (s = a ∨ (a ∈ W ∧ G.InternalWalkIn W s a) ∨
        (v ∈ G.V ∧ v ∉ W ∧ (s, v) ∈ (G.ominus W).E ∧
          (a = v ∨ (a ∈ W ∧ G.InternalWalkIn W v a)))) →
      (G.ominus W).InternalWalkIn {v} s b := by
    intro a b hw
    induction hw with
    | @edge a b hab =>
      intro s hsV hsI hbI hcase
      have hbW : b ∉ W := fun h ↦ hbI (mem_insert_of_mem h)
      have hbV : b ∈ G.V := G.snd_mem_V hab
      have hEdge : ∀ {p : V}, p ∈ G.V → p ∉ W → G.InternalWalkIn W p b →
          (p, b) ∈ (G.ominus W).E := fun hpV hpW hpb ↦ by
        rw [ominus_E_of_nonempty hneW, mem_ominusArcs]
        exact ⟨⟨hpV, hpW⟩, ⟨hbV, hbW⟩, hpb⟩
      rcases hcase with hsa_eq | ⟨_, hsa⟩ | ⟨hvV, hvW, hsv, hav_eq | ⟨_, hva⟩⟩
      · rw [← hsa_eq] at hab
        exact InternalWalkIn.edge
          (hEdge hsV (fun h ↦ hsI (mem_insert_of_mem h)) (InternalWalkIn.edge hab))
      · exact InternalWalkIn.edge
          (hEdge hsV (fun h ↦ hsI (mem_insert_of_mem h))
            (hsa.trans (by assumption) (InternalWalkIn.edge hab)))
      · rw [hav_eq] at hab
        exact InternalWalkIn.cons hsv (mem_singleton_self v)
          (InternalWalkIn.edge (hEdge hvV hvW (InternalWalkIn.edge hab)))
      · exact InternalWalkIn.cons hsv (mem_singleton_self v)
          (InternalWalkIn.edge
            (hEdge hvV hvW (hva.trans (by assumption) (InternalWalkIn.edge hab))))
    | @cons a a' b haa' ha'I _ ih =>
      intro s hsV hsI hbI hcase
      have ha'V : a' ∈ G.V := G.snd_mem_V haa'
      apply ih hsV hsI hbI
      by_cases ha'W : a' ∈ W
      · rcases hcase with hsa_eq | ⟨haW, hsa⟩ | ⟨hvV, hvW, hsv, hav_eq | ⟨haW, hva⟩⟩
        · rw [← hsa_eq] at haa'
          exact Or.inr (Or.inl ⟨ha'W, InternalWalkIn.edge haa'⟩)
        · exact Or.inr (Or.inl ⟨ha'W, hsa.trans haW (InternalWalkIn.edge haa')⟩)
        · rw [hav_eq] at haa'
          exact Or.inr (Or.inr ⟨hvV, hvW, hsv, Or.inr ⟨ha'W, InternalWalkIn.edge haa'⟩⟩)
        · exact Or.inr (Or.inr
            ⟨hvV, hvW, hsv, Or.inr ⟨ha'W, hva.trans haW (InternalWalkIn.edge haa')⟩⟩)
      · have ha'v : a' = v := by
          rcases mem_insert.mp ha'I with h | h
          · exact h
          · exact (ha'W h).elim
        rw [ha'v] at haa' ha'V ha'W
        have hsv_of : G.InternalWalkIn W s v → (s, v) ∈ (G.ominus W).E := fun hsvw ↦ by
          rw [ominus_E_of_nonempty hneW, mem_ominusArcs]
          exact ⟨⟨hsV, fun h ↦ hsI (mem_insert_of_mem h)⟩, ⟨ha'V, ha'W⟩, hsvw⟩
        rcases hcase with hsa_eq | ⟨haW, hsa⟩ | ⟨_, _, _, hav_eq | ⟨haW, hva⟩⟩
        · rw [← hsa_eq] at haa'
          exact Or.inr (Or.inr ⟨ha'V, ha'W, hsv_of (InternalWalkIn.edge haa'), Or.inl ha'v⟩)
        · exact Or.inr (Or.inr
            ⟨ha'V, ha'W, hsv_of (hsa.trans haW (InternalWalkIn.edge haa')), Or.inl ha'v⟩)
        · rw [hav_eq] at haa'
          exact (G.not_mem_E_self v haa').elim
        · exact (G.acyclic v ha'V ((hva.trans haW (InternalWalkIn.edge haa')).to_transGen)).elim
  have hWalk_back : ∀ {p q : V}, (G.ominus W).InternalWalkIn {v} p q →
      G.InternalWalkIn (insert v W) p q := by
    intro p q hw
    induction hw with
    | @edge a b hab =>
      rw [ominus_E_of_nonempty hneW, mem_ominusArcs] at hab
      exact hab.2.2.mono (subset_insert v W)
    | @cons a w b haw hw _ ih =>
      have hwv : w = v := mem_singleton.mp hw
      rw [hwv] at haw ih
      rw [ominus_E_of_nonempty hneW, mem_ominusArcs] at haw
      exact (haw.2.2.mono (subset_insert v W)).trans (mem_insert_self v W) ih
  ext e
  · rw [ominus_V_of_nonempty hne, ominus_V_of_nonempty hne_s, ominus_V_of_nonempty hneW]
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    tauto
  · rw [ominus_E_of_nonempty hne, mem_ominusArcs,
      ominus_E_of_nonempty hne_s, mem_ominusArcs,
      mem_ominus_V_of_nonempty hneW, mem_ominus_V_of_nonempty hneW,
      mem_insert, mem_insert, mem_singleton, mem_singleton]
    constructor
    · rintro ⟨⟨he1V, he1⟩, ⟨he2V, he2⟩, hw⟩
      rw [not_or] at he1 he2
      exact ⟨⟨⟨he1V, he1.2⟩, he1.1⟩, ⟨⟨he2V, he2.2⟩, he2.1⟩,
        hInv hw he1V (by simp [he1.1, he1.2]) (by simp [he2.1, he2.2]) (Or.inl rfl)⟩
    · rintro ⟨⟨⟨he1V, he1W⟩, he1v⟩, ⟨⟨he2V, he2W⟩, he2v⟩, hw⟩
      exact ⟨⟨he1V, not_or.mpr ⟨he1v, he1W⟩⟩, ⟨he2V, not_or.mpr ⟨he2v, he2W⟩⟩, hWalk_back hw⟩

end DAG

/-! ### 3. LCA-Relations and Encoding -/

/-- If a class $\mathcal{C}$ of DAGs is encoded by $\trianglelefteq$, then every subclass
$\mathcal{C}' \subseteq \mathcal{C}$ is encoded by $\trianglelefteq$. -/
theorem IsEncodedByRel.mono {C C' : Set (DAG V)} (h : C' ⊆ C) (hC : IsEncodedByRel C) :
    IsEncodedByRel C' :=
  fun G hG H hH ↦ hC G (h hG) H (h hH)

/-- If a class $\mathcal{C}$ of DAGs is encoded by $\blacktriangleleft$, then every subclass
$\mathcal{C}' \subseteq \mathcal{C}$ is encoded by $\blacktriangleleft$. -/
theorem IsEncodedByStrictRel.mono {C C' : Set (DAG V)} (h : C' ⊆ C)
    (hC : IsEncodedByStrictRel C) :
    IsEncodedByStrictRel C' :=
  fun G hG H hH ↦ hC G (h hG) H (h hH)

/-- If a class $\mathcal{C}$ of DAGs is encoded by $\trianglelefteq^3$, then every subclass
$\mathcal{C}' \subseteq \mathcal{C}$ is encoded by $\trianglelefteq^3$. -/
theorem IsEncodedByRel3.mono {C C' : Set (DAG V)} (h : C' ⊆ C) (hC : IsEncodedByRel3 C) :
    IsEncodedByRel3 C' :=
  fun G hG H hH ↦ hC G (h hG) H (h hH)

/-- If a class $\mathcal{C}$ of DAGs is encoded by $\blacktriangleleft^3$, then every subclass
$\mathcal{C}' \subseteq \mathcal{C}$ is encoded by $\blacktriangleleft^3$. -/
theorem IsEncodedByStrictRel3.mono {C C' : Set (DAG V)} (h : C' ⊆ C)
    (hC : IsEncodedByStrictRel3 C) :
    IsEncodedByStrictRel3 C' :=
  fun G hG H hH ↦ hC G (h hG) H (h hH)

namespace DAG

/-- For every $x \in V$, $x \in \mathrm{leaves}(G) \iff (xx, xx) \in \trianglelefteq_G$. -/
theorem mem_leaves_iff_pairSet_self_mem_lcaRel {G : DAG V} {x : V} :
    (pairSet x x, pairSet x x) ∈ G.lcaRel ↔ x ∈ G.leaves := by
  constructor
  · intro h
    rcases (mem_lcaRel.mp h).1 |> mem_pairs2.mp with ⟨a, ha, b, _, heq⟩
    rw [pairSet_self] at heq
    exact (pairSet_eq_singleton_iff.mp heq).1 ▸ ha
  · intro hx
    rw [pairSet_mem_lcaRel hx hx hx hx]
    have hxV := G.leaves_subset_V hx
    exact ⟨x, x, G.isUniqueLCA_self hxV, G.isUniqueLCA_self hxV, G.anc_refl hxV⟩

/-- Equal pairwise LCA relations imply equal leaf sets:
$\trianglelefteq_G = \trianglelefteq_H \implies \mathrm{leaves}(G) = \mathrm{leaves}(H)$. -/
theorem leaves_eq_of_lcaRel_eq {G H : DAG V} (h : G.lcaRel = H.lcaRel) :
    G.leaves = H.leaves := by
  ext x
  rw [← mem_leaves_iff_pairSet_self_mem_lcaRel, h, mem_leaves_iff_pairSet_self_mem_lcaRel]

/-- A pair $p$ belongs to $\mathrm{supp}_{\trianglelefteq_G}$ if and only if
$p \in \mathcal{P}_2(\mathrm{leaves}(G))$ and $\mathrm{lca}_G(p)$ is well-defined. -/
theorem mem_relSupport_lcaRel_iff {G : DAG V} {p : Finset V} :
    p ∈ relSupport G.lcaRel ↔ p ∈ pairs2 G.leaves ∧ ∃ u, G.IsSetUniqueLCA p u := by
  rw [mem_relSupport]
  constructor
  · rintro ⟨q, hpq | hqp⟩
    · rcases mem_lcaRel.mp hpq with ⟨hp, _, u, _, hu, _, _⟩
      exact ⟨hp, u, hu⟩
    · rcases mem_lcaRel.mp hqp with ⟨_, hp, _, u, _, hu, _⟩
      exact ⟨hp, u, hu⟩
  · rintro ⟨hp, u, hu⟩
    exact ⟨p, Or.inl (mem_lcaRel.mpr ⟨hp, hp, u, u, hu, hu, G.anc_refl hu.1.1.1⟩)⟩

/-- For any DAG $G$, $(p, q) \in \blacktriangleleft_G \iff
(p, q) \in \trianglelefteq_G \land (q, p) \notin \trianglelefteq_G$. -/
theorem mem_strictLcaRel_iff_mem_lcaRel_not_symm {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.strictLcaRel ↔ (p, q) ∈ G.lcaRel ∧ (q, p) ∉ G.lcaRel := by
  simp only [mem_strictLcaRel, mem_lcaRel]
  constructor
  · rintro ⟨hp, hq, u, v, hu, hv, huv⟩
    refine ⟨⟨hp, hq, u, v, hu, hv, huv.1⟩, ?_⟩
    rintro ⟨_, _, v', u', hv', hu', hvu⟩
    have hv_eq := G.isSetUniqueLCA_unique hv' hv
    have hu_eq := G.isSetUniqueLCA_unique hu' hu
    subst hv_eq hu_eq
    exact huv.2 (G.anc_antisymm huv.1 hvu)
  · rintro ⟨⟨hp, hq, u, v, hu, hv, huv⟩, hnot⟩
    refine ⟨hp, hq, u, v, hu, hv, huv, ?_⟩
    rintro rfl
    exact hnot ⟨hq, hp, u, u, hv, hu, G.anc_refl hu.1.1.1⟩

/-- For any DAG $G$, $p \in \mathrm{supp}_{\blacktriangleleft_G}^+$ (with respect to
$X = \mathrm{leaves}(G)$) if and only if $p \in \mathrm{supp}_{\trianglelefteq_G}$. -/
theorem mem_relSupportPlus_strictLcaRel_iff {G : DAG V} {p : Finset V} :
    p ∈ relSupportPlus G.leaves G.strictLcaRel ↔ p ∈ relSupport G.lcaRel := by
  rw [mem_relSupportPlus, mem_relSupport_lcaRel_iff]
  constructor
  · rintro (hsupp | ⟨x, hx, rfl⟩)
    · rcases mem_relSupport.mp hsupp with ⟨q, hpq | hqp⟩
      · rcases mem_strictLcaRel.mp hpq with ⟨hp, _, u, _, hu, _, _⟩
        exact ⟨hp, u, hu⟩
      · rcases mem_strictLcaRel.mp hqp with ⟨_, hp, _, u, _, hu, _⟩
        exact ⟨hp, u, hu⟩
    · refine ⟨pairSet_mem_pairs2 hx hx, x, ?_⟩
      rw [isSetUniqueLCA_pairSet_iff]
      exact G.isUniqueLCA_self (G.leaves_subset_V hx)
  · rintro ⟨hp, u, hu⟩
    rcases mem_pairs2.mp hp with ⟨a, ha, b, hb, rfl⟩
    by_cases hab : a = b
    · subst hab
      exact Or.inr ⟨a, ha, rfl⟩
    · refine Or.inl (mem_relSupport.mpr ⟨pairSet a a, Or.inr ?_⟩)
      rw [mem_strictLcaRel]
      have haV := G.leaves_subset_V ha
      have haLCA : G.IsSetUniqueLCA (pairSet a a) a := by
        rw [isSetUniqueLCA_pairSet_iff]
        exact G.isUniqueLCA_self haV
      have hau : G.Anc a u := hu.1.1.2 a (by simp)
      have hbu : G.Anc b u := hu.1.1.2 b (by simp)
      have hne : a ≠ u := by
        rintro rfl
        exact hab (G.anc_leaf_eq ha hbu).symm
      exact ⟨pairSet_mem_pairs2 ha ha, hp, a, u, haLCA, hu, hau, hne⟩

/-- Explicit characterization of $\trianglelefteq_G$ in terms of $\blacktriangleleft_G$ and
$X = \mathrm{leaves}(G)$. -/
theorem mem_lcaRel_iff_of_strictLcaRel {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.lcaRel ↔
      p ∈ relSupportPlus G.leaves G.strictLcaRel ∧
      q ∈ relSupportPlus G.leaves G.strictLcaRel ∧
      ∀ z ∈ p, q = pairSet z z ∨ (pairSet z z, q) ∈ G.strictLcaRel := by
  rw [mem_relSupportPlus_strictLcaRel_iff, mem_relSupportPlus_strictLcaRel_iff,
    mem_relSupport_lcaRel_iff, mem_relSupport_lcaRel_iff]
  constructor
  · rintro hpq
    rcases mem_lcaRel.mp hpq with ⟨hp, hq, u, v, hu, hv, huv⟩
    refine ⟨⟨hp, u, hu⟩, ⟨hq, v, hv⟩, fun z hzp ↦ ?_⟩
    have hzL : z ∈ G.leaves := subset_of_mem_pairs2 hp hzp
    have hzV : z ∈ G.V := G.leaves_subset_V hzL
    have hzLCA : G.IsSetUniqueLCA (pairSet z z) z := by
      rw [isSetUniqueLCA_pairSet_iff]
      exact G.isUniqueLCA_self hzV
    have hzv : G.Anc z v := G.anc_trans (hu.1.1.2 z hzp) huv
    by_cases hzv_eq : z = v
    · left
      ext w
      rw [mem_pairSet, or_self]
      constructor
      · intro hwq
        have hwv : G.Anc w z := hzv_eq ▸ hv.1.1.2 w hwq
        exact G.anc_leaf_eq hzL hwv
      · intro hwz
        rw [hwz]
        rcases nonempty_of_mem_pairs2 hq with ⟨w₀, hw₀⟩
        have hw₀z : w₀ = z := G.anc_leaf_eq hzL (hzv_eq ▸ hv.1.1.2 w₀ hw₀)
        exact hw₀z ▸ hw₀
    · right
      exact mem_strictLcaRel.mpr ⟨pairSet_mem_pairs2 hzL hzL, hq, z, v, hzLCA, hv, hzv, hzv_eq⟩
  · rintro ⟨⟨hp, u, hu⟩, ⟨hq, v, hv⟩, hall⟩
    refine mem_lcaRel.mpr ⟨hp, hq, u, v, hu, hv, ?_⟩
    have hCA : G.IsSetCommonAnc p v := by
      refine ⟨hv.1.1.1, fun z hzp ↦ ?_⟩
      rcases hall z hzp with hqz | hstrict
      · rw [hqz] at hv
        exact hv.1.1.2 z (by simp)
      · rcases mem_strictLcaRel.mp hstrict with ⟨_, _, z', v', hz', hv', hzv'⟩
        have hzL : z ∈ G.leaves := subset_of_mem_pairs2 hp hzp
        have hzLCA : G.IsSetUniqueLCA (pairSet z z) z := by
          rw [isSetUniqueLCA_pairSet_iff]
          exact G.isUniqueLCA_self (G.leaves_subset_V hzL)
        have hz_eq := G.isSetUniqueLCA_unique hz' hzLCA
        have hv_eq := G.isSetUniqueLCA_unique hv' hv
        rw [← hz_eq, ← hv_eq]
        exact hzv'.1
    exact (isSetUniqueLCA_iff_least.mp hu).2 v hCA

/-- For all DAGs $G$ and $H$ on the same leaf set $X$, we have
$\trianglelefteq_G = \trianglelefteq_H \iff \blacktriangleleft_G = \blacktriangleleft_H$. -/
theorem lcaRel_eq_iff_strictLcaRel_eq {G H : DAG V} (hleaves : G.leaves = H.leaves) :
    G.lcaRel = H.lcaRel ↔ G.strictLcaRel = H.strictLcaRel := by
  constructor
  · intro h
    ext ⟨p, q⟩
    simp only [mem_strictLcaRel_iff_mem_lcaRel_not_symm, h]
  · intro h
    ext ⟨p, q⟩
    simp only [mem_lcaRel_iff_of_strictLcaRel, h, hleaves]

end DAG

/-- A class $\mathcal{C}$ of DAGs on the same leaf set $X$ is encoded by $\trianglelefteq$ if and
only if $\mathcal{C}$ is encoded by $\blacktriangleleft$. -/
theorem isEncodedByRel_iff_isEncodedByStrictRel {C : Set (DAG V)} {X : Finset V}
    (hX : ∀ G ∈ C, G.IsOn X) :
    IsEncodedByRel C ↔ IsEncodedByStrictRel C := by
  simp only [isEncodedByRel_def, isEncodedByStrictRel_def]
  refine forall₂_congr fun G hG ↦ forall₂_congr fun H hH ↦ ?_
  have hleaves : G.leaves = H.leaves := (hX G hG).trans (hX H hH).symm
  rw [DAG.lcaRel_eq_iff_strictLcaRel_eq hleaves]

end Foundational
end Papers.arxiv_2606_16963

