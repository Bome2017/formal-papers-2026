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

public import Papers.arxiv_2606_16963.Defs

/-!
# DAG Operators, Clusters, Hasse Diagrams, Regularity, and LCA Relations

This module defines the operators, cluster constructions, LCA relations, and encoding predicates
from Marc Hellmuth, Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with
Least Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Shortcut deletion, isomorphisms, and clusters**:
   shortcut-free reduction `DAG.shortcutFree` ($G^-$), graph isomorphism `DAG.GraphIso`
   ($G \approx H$), leaf-fixing isomorphism `DAG.Iso` ($G \simeq H$), vertex clusters `DAG.cluster`
   ($\mathtt{C}_G(v)$), and cluster family `DAG.clusters` ($\mathfrak{C}(G)$).
2. **Hasse diagrams and regular DAGs**:
   `subsetHasseArcs`, `subsetHasseDAG` ($\mathscr{H}(\mathfrak{C}, \subseteq)$),
   `DAG.clusterHasseDAG`, and `DAG.IsRegular`.
3. **The $\ominus$-operator and 2-regularization**:
   single-vertex removal `DAG.ominusVert` ($G \ominus v$), walk predicate `DAG.InternalWalkIn`,
   subset removal `DAG.ominus` ($G \ominus W$), 2-lca-relevant vertices `DAG.lca2Verts`
   ($\mathfrak{lca}_2(G)$), complement `DAG.notLca2Verts` ($\overline{\mathfrak{lca}}_2(G)$),
   `DAG.lca2Clusters` ($\mathfrak{C}^{\mathfrak{lca}_2}(G)$), and 2-regularization `DAG.reg₂`
   ($\mathrm{Reg}_2(G)$).
4. **LCA relations and encoding predicates**:
   `DAG.lcaRel` ($\trianglelefteq_G$), `DAG.strictLcaRel` ($\blacktriangleleft_G$),
   `DAG.lcaRel3` ($\trianglelefteq_G^3$), `DAG.strictLcaRel3` ($\blacktriangleleft_G^3$),
   `DAG.lcaRel3X` ($\trianglelefteq_G^{3,X}$), `IsEncodedByRel`, `IsEncodedByStrictRel`,
   `IsEncodedByRel3`, and `IsEncodedByStrictRel3`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{sec:prelim}`, `\label{sec:triple}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Function Relation

namespace DAG
section Operators
variable {V : Type*}

/-! ### 1. Shortcut Deletion, Isomorphisms, and Clusters -/

/-- The shortcut-free version $G^-$ of a DAG $G$, obtained by removing all shortcuts from $E(G)$. -/
noncomputable def shortcutFree (G : DAG V) : DAG V where
  V := G.V
  E := by classical exact G.E.filter (fun e ↦ ¬ G.IsShortcut e.1 e.2)
  v_nonempty := G.v_nonempty
  edges_valid := by
    intro e he
    classical
    exact G.edges_valid e (mem_filter.mp he).1
  acyclic := by
    intro v hv htr
    have hSub : ∀ a b,
        TransGen (fun u w ↦ (u, w) ∈
          (by classical exact G.E.filter (fun e ↦ ¬ G.IsShortcut e.1 e.2))) a b →
        TransGen (fun u w ↦ (u, w) ∈ G.E) a b := by
      intro a b h
      induction h with
      | single hab =>
        classical
        exact TransGen.single (mem_filter.mp hab).1
      | tail _ hbc ih =>
        classical
        exact TransGen.tail ih (mem_filter.mp hbc).1
    exact G.acyclic v hv (hSub v v htr)

@[simp]
theorem shortcutFree_V (G : DAG V) : G.shortcutFree.V = G.V := rfl

@[simp]
theorem mem_shortcutFree_E {G : DAG V} {u w : V} :
    (u, w) ∈ G.shortcutFree.E ↔ (u, w) ∈ G.E ∧ ¬ G.IsShortcut u w := by
  change (u, w) ∈ (by classical exact G.E.filter (fun e ↦ ¬ G.IsShortcut e.1 e.2)) ↔ _
  classical
  exact mem_filter

/-- Two DAGs $G$ and $H$ (possibly over different vertex types) are graph isomorphic ($G \approx H$)
if there is a bijection $\varphi : V(G) \simeq V(H)$ preserving and reflecting directed arcs. -/
def GraphIso {W : Type*} (G : DAG V) (H : DAG W) : Prop :=
  ∃ φ : G.V ≃ H.V, ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E

/-- Definitional unfolding of `DAG.GraphIso`. -/
lemma graphIso_def {W : Type*} (G : DAG V) (H : DAG W) :
    G.GraphIso H =
      (∃ φ : G.V ≃ H.V, ∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) := rfl

/-- Two DAGs $G$ and $H$ are isomorphic ($G \simeq H$) if they have the same leaf set $X$ and there
is a graph isomorphism $\varphi : V(G) \simeq V(H)$ fixing every leaf $x \in X$. -/
def Iso (G H : DAG V) : Prop :=
  G.leaves = H.leaves ∧
    ∃ φ : G.V ≃ H.V,
      (∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) ∧
      (∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = x.1)

/-- Definitional unfolding of `DAG.Iso`. -/
lemma iso_def (G H : DAG V) :
    G.Iso H =
      (G.leaves = H.leaves ∧
        ∃ φ : G.V ≃ H.V,
          (∀ u v : G.V, (u.1, v.1) ∈ G.E ↔ ((φ u).1, (φ v).1) ∈ H.E) ∧
          (∀ x : G.V, x.1 ∈ G.leaves → (φ x).1 = x.1)) := rfl

/-- The cluster $\mathtt{C}_G(v) = \{x \in \mathrm{leaves}(G) \mid x \preceq_G v\}$ of a vertex
$v$ in $G$. -/
noncomputable def cluster (G : DAG V) (v : V) : Finset V := by
  classical exact G.leaves.filter (fun x ↦ G.Anc x v)

@[simp]
theorem mem_cluster {G : DAG V} {v x : V} :
    x ∈ G.cluster v ↔ x ∈ G.leaves ∧ G.Anc x v := by
  change x ∈ (by classical exact G.leaves.filter (fun x ↦ G.Anc x v)) ↔ _
  classical
  exact mem_filter

theorem cluster_subset_leaves (G : DAG V) (v : V) : G.cluster v ⊆ G.leaves := by
  intro x hx
  exact (mem_cluster.mp hx).1

theorem cluster_nonempty {G : DAG V} {v : V} (hv : v ∈ G.V) : (G.cluster v).Nonempty := by
  rcases G.exists_leaf_anc hv with ⟨x, hx, hxv⟩
  exact ⟨x, mem_cluster.mpr ⟨hx, hxv⟩⟩

@[simp]
theorem cluster_leaf {G : DAG V} {x : V} (hx : x ∈ G.leaves) :
    G.cluster x = {x} := by
  ext y
  rw [mem_cluster, mem_singleton]
  refine ⟨fun ⟨_, hyx⟩ ↦ G.anc_leaf_eq hx hyx, ?_⟩
  rintro rfl
  exact ⟨hx, G.anc_refl (G.leaves_subset_V hx)⟩

theorem cluster_mono {G : DAG V} {u v : V} (h : G.Anc u v) :
    G.cluster u ⊆ G.cluster v := by
  intro x hx
  rcases mem_cluster.mp hx with ⟨hxL, hxu⟩
  exact mem_cluster.mpr ⟨hxL, G.anc_trans hxu h⟩

/-- The set system $\mathfrak{C}(G) = \{\mathtt{C}_G(v) \mid v \in V(G)\}$ of all clusters of
$G$. -/
noncomputable def clusters (G : DAG V) : Finset (Finset V) := by
  classical exact G.V.image G.cluster

@[simp]
theorem mem_clusters {G : DAG V} {C : Finset V} :
    C ∈ G.clusters ↔ ∃ v ∈ G.V, G.cluster v = C := by
  change C ∈ (by classical exact G.V.image G.cluster) ↔ _
  classical
  simp

theorem clusters_nonempty (G : DAG V) : G.clusters.Nonempty := by
  classical
  exact G.v_nonempty.image G.cluster

end Operators
end DAG

/-! ### 2. Hasse Diagrams and Regular DAGs -/

section HasseAndRegular
variable {V : Type*}

/-- The arc set of the Hasse diagram $\mathscr{H}(\mathfrak{C}, \subseteq)$ of a finite set system
$\mathfrak{C}$ ordered by subset inclusion $\subseteq$: $(A, B)$ is an arc if $B \subsetneq A$ and
there is no $C \in \mathfrak{C}$ with $B \subsetneq C \subsetneq A$. -/
noncomputable def subsetHasseArcs (C : Finset (Finset V)) : Finset (Finset V × Finset V) := by
  classical
  exact (C ×ˢ C).filter (fun p ↦ p.2 ⊂ p.1 ∧ ∀ D ∈ C, p.2 ⊆ D → D ⊆ p.1 → D = p.1 ∨ D = p.2)

@[simp]
theorem mem_subsetHasseArcs {C : Finset (Finset V)} {A B : Finset V} :
    (A, B) ∈ subsetHasseArcs C ↔
      A ∈ C ∧ B ∈ C ∧ B ⊂ A ∧ ∀ D ∈ C, B ⊆ D → D ⊆ A → D = A ∨ D = B := by
  change (A, B) ∈ (by
    classical
    exact (C ×ˢ C).filter
      (fun p ↦ p.2 ⊂ p.1 ∧ ∀ D ∈ C, p.2 ⊆ D → D ⊆ p.1 → D = p.1 ∨ D = p.2)) ↔ _
  classical
  simp [and_assoc]

/-- The Hasse diagram $\mathscr{H}(\mathfrak{C}, \subseteq)$ of a non-empty finite set system
$\mathfrak{C}$ as a `DAG (Finset V)`. -/
noncomputable def subsetHasseDAG (C : Finset (Finset V)) (hC : C.Nonempty) : DAG (Finset V) where
  V := C
  E := subsetHasseArcs C
  v_nonempty := hC
  edges_valid := by
    intro e he
    rcases mem_subsetHasseArcs.mp he with ⟨h1, h2, _, _⟩
    exact ⟨h1, h2⟩
  acyclic := by
    intro A _ htr
    have hSub : ∀ X Y, TransGen (fun U W ↦ (U, W) ∈ subsetHasseArcs C) X Y → Y ⊂ X := by
      intro X Y h
      induction h with
      | single hXY => exact (mem_subsetHasseArcs.mp hXY).2.2.1
      | tail _ hYZ ih => exact (mem_subsetHasseArcs.mp hYZ).2.2.1.trans ih
    exact ssubset_irrefl A (hSub A A htr)

@[simp]
theorem subsetHasseDAG_V (C : Finset (Finset V)) (hC : C.Nonempty) :
    (subsetHasseDAG C hC).V = C := rfl

@[simp]
theorem subsetHasseDAG_E (C : Finset (Finset V)) (hC : C.Nonempty) :
    (subsetHasseDAG C hC).E = subsetHasseArcs C := rfl

namespace DAG

/-- The Hasse diagram $\mathscr{H}(\mathfrak{C}(G), \subseteq)$ of the cluster system of $G$. -/
noncomputable def clusterHasseDAG (G : DAG V) : DAG (Finset V) :=
  subsetHasseDAG G.clusters G.clusters_nonempty

/-- Definitional unfolding of `DAG.clusterHasseDAG`. -/
lemma clusterHasseDAG_def (G : DAG V) :
    G.clusterHasseDAG = subsetHasseDAG G.clusters G.clusters_nonempty := rfl

/-- A DAG $G = (V, E)$ is regular if the map $v \mapsto \mathtt{C}_G(v)$
is a graph isomorphism between $G$ and $\mathscr{H}(\mathfrak{C}(G), \subseteq)$. -/
def IsRegular (G : DAG V) : Prop :=
  (∀ u ∈ G.V, ∀ v ∈ G.V, G.cluster u = G.cluster v → u = v) ∧
    (∀ u ∈ G.V, ∀ v ∈ G.V,
      (u, v) ∈ G.E ↔ (G.cluster u, G.cluster v) ∈ subsetHasseArcs G.clusters)

/-- Definitional unfolding of `DAG.IsRegular`. -/
lemma isRegular_def (G : DAG V) :
    G.IsRegular =
      ((∀ u ∈ G.V, ∀ v ∈ G.V, G.cluster u = G.cluster v → u = v) ∧
        (∀ u ∈ G.V, ∀ v ∈ G.V,
          (u, v) ∈ G.E ↔ (G.cluster u, G.cluster v) ∈ subsetHasseArcs G.clusters)) := rfl

theorem isRegular_iff {G : DAG V} :
    G.IsRegular ↔
      (∀ u ∈ G.V, ∀ v ∈ G.V, G.cluster u = G.cluster v → u = v) ∧
        (∀ u ∈ G.V, ∀ v ∈ G.V,
          (u, v) ∈ G.E ↔ (G.cluster u, G.cluster v) ∈ subsetHasseArcs G.clusters) := .rfl

/-! ### 3. The $\ominus$-Operator and 2-Regularization -/

/-- The arc set of $G \ominus v$: $(p, q)$ with $p \neq v$ and $q \neq v$
such that $(p, q) \in E(G)$ or ($(p, v) \in E(G)$ and $(v, q) \in E(G)$). -/
noncomputable def ominusVertArcs (G : DAG V) (v : V) : Finset (V × V) := by
  classical
  exact ((G.V.erase v) ×ˢ (G.V.erase v)).filter
    (fun e ↦ (e.1, e.2) ∈ G.E ∨ ((e.1, v) ∈ G.E ∧ (v, e.2) ∈ G.E))

@[simp]
theorem mem_ominusVertArcs {G : DAG V} {v p q : V} :
    (p, q) ∈ G.ominusVertArcs v ↔
      p ∈ G.V ∧ p ≠ v ∧ q ∈ G.V ∧ q ≠ v ∧
        ((p, q) ∈ G.E ∨ ((p, v) ∈ G.E ∧ (v, q) ∈ G.E)) := by
  change (p, q) ∈ (by
    classical
    exact ((G.V.erase v) ×ˢ (G.V.erase v)).filter
      (fun e ↦ (e.1, e.2) ∈ G.E ∨ ((e.1, v) ∈ G.E ∧ (v, e.2) ∈ G.E))) ↔ _
  classical
  simp only [mem_filter, mem_product, mem_erase]
  tauto

/-- $G \ominus v$ removes the vertex $v$ (given that
$V(G) \setminus \{v\} \neq \emptyset$) and reconnects each parent of $v$ directly to each child
of $v$. -/
noncomputable def ominusVert [DecidableEq V] (G : DAG V) (v : V)
    (hne : (G.V.erase v).Nonempty) : DAG V where
  V := G.V.erase v
  E := G.ominusVertArcs v
  v_nonempty := hne
  edges_valid := by
    intro e he
    rcases mem_ominusVertArcs.mp he with ⟨hpV, hpv, hqV, hqv, _⟩
    exact ⟨mem_erase.mpr ⟨hpv, hpV⟩, mem_erase.mpr ⟨hqv, hqV⟩⟩
  acyclic := by
    intro u hu htr
    have hSub : ∀ a b, TransGen (fun x y ↦ (x, y) ∈ G.ominusVertArcs v) a b →
        TransGen (fun x y ↦ (x, y) ∈ G.E) a b := by
      intro a b h
      induction h with
      | single hab =>
        rcases (mem_ominusVertArcs.mp hab).2.2.2.2 with hE | ⟨h1, h2⟩
        · exact TransGen.single hE
        · exact TransGen.tail (TransGen.single h1) h2
      | tail _ hbc ih =>
        rcases (mem_ominusVertArcs.mp hbc).2.2.2.2 with hE | ⟨h1, h2⟩
        · exact TransGen.tail ih hE
        · exact TransGen.tail (TransGen.tail ih h1) h2
    exact G.acyclic u (mem_erase.mp hu).2 (hSub u u htr)

@[simp]
theorem ominusVert_V [DecidableEq V] (G : DAG V) (v : V) (hne : (G.V.erase v).Nonempty) :
    (G.ominusVert v hne).V = G.V.erase v := rfl

@[simp]
theorem ominusVert_E [DecidableEq V] (G : DAG V) (v : V) (hne : (G.V.erase v).Nonempty) :
    (G.ominusVert v hne).E = G.ominusVertArcs v := rfl

/-- A directed walk in $G$ from $p$ to $q$ whose internal vertices all belong to $W$. -/
inductive InternalWalkIn (G : DAG V) (W : Finset V) : V → V → Prop
  | edge {p q : V} (h : (p, q) ∈ G.E) : G.InternalWalkIn W p q
  | cons {p w q : V} (hpw : (p, w) ∈ G.E) (hw : w ∈ W) (hwq : G.InternalWalkIn W w q) :
      G.InternalWalkIn W p q

theorem InternalWalkIn.trans {G : DAG V} {W : Finset V} {p w q : V}
    (hpw : G.InternalWalkIn W p w) (hw : w ∈ W) (hwq : G.InternalWalkIn W w q) :
    G.InternalWalkIn W p q := by
  induction hpw with
  | edge h => exact InternalWalkIn.cons h hw hwq
  | cons h1 h2 _ ih => exact InternalWalkIn.cons h1 h2 (ih hw hwq)

theorem InternalWalkIn.to_transGen {G : DAG V} {W : Finset V} {p q : V}
    (h : G.InternalWalkIn W p q) : TransGen (fun a b ↦ (a, b) ∈ G.E) p q := by
  induction h with
  | edge h => exact TransGen.single h
  | cons hpw _ _ ih => exact TransGen.head hpw ih

theorem InternalWalkIn.mono {G : DAG V} {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {p q : V}
    (h : G.InternalWalkIn W₁ p q) : G.InternalWalkIn W₂ p q := by
  induction h with
  | edge h => exact InternalWalkIn.edge h
  | cons hpw hw _ ih => exact InternalWalkIn.cons hpw (hW hw) ih

/-- The arc set of $G \ominus W$ for a vertex subset $W \subseteq V(G)$: $(p, q)$ with
$p, q \in V(G) \setminus W$ joined by a non-empty directed walk in $G$ whose internal vertices lie
in $W$. -/
noncomputable def ominusArcs (G : DAG V) (W : Finset V) : Finset (V × V) := by
  classical
  exact ((G.V \ W) ×ˢ (G.V \ W)).filter (fun e ↦ G.InternalWalkIn W e.1 e.2)

@[simp]
theorem mem_ominusArcs {G : DAG V} {W : Finset V} {p q : V} :
    (p, q) ∈ G.ominusArcs W ↔ (p ∈ G.V ∧ p ∉ W) ∧ (q ∈ G.V ∧ q ∉ W) ∧ G.InternalWalkIn W p q := by
  change (p, q) ∈ (by
    classical
    exact ((G.V \ W) ×ˢ (G.V \ W)).filter (fun e ↦ G.InternalWalkIn W e.1 e.2)) ↔ _
  classical
  simp [and_assoc]

/-- The DAG $G \ominus W$ obtained by removing a set of vertices $W \subseteq V(G)$ (with
$V(G) \setminus W \neq \emptyset$, or defaulting to $G$ if $V(G) \setminus W = \emptyset$). -/
noncomputable def ominus (G : DAG V) (W : Finset V) : DAG V := by
  classical
  exact if hne : (G.V \ W).Nonempty then
    { V := G.V \ W
      E := G.ominusArcs W
      v_nonempty := hne
      edges_valid := by
        intro e he
        rcases mem_ominusArcs.mp he with ⟨h1, h2, _⟩
        exact ⟨mem_sdiff.mpr h1, mem_sdiff.mpr h2⟩
      acyclic := by
        intro v hv htr
        have hSub : ∀ a b, TransGen (fun u w ↦ (u, w) ∈ G.ominusArcs W) a b →
            TransGen (fun u w ↦ (u, w) ∈ G.E) a b := by
          intro a b h
          induction h with
          | single hab => exact (mem_ominusArcs.mp hab).2.2.to_transGen
          | tail _ hbc ih => exact ih.trans (mem_ominusArcs.mp hbc).2.2.to_transGen
        exact G.acyclic v (mem_sdiff.mp hv).1 (hSub v v htr) }
  else G

theorem ominus_V_of_nonempty [DecidableEq V] {G : DAG V} {W : Finset V}
    (hne : ∃ x ∈ G.V, x ∉ W) :
    (G.ominus W).V = G.V \ W := by
  unfold ominus
  split_ifs with h
  · ext x; simp
  · rcases hne with ⟨x, hxV, hxW⟩
    exact (h ⟨x, by simp [hxV, hxW]⟩).elim

theorem mem_ominus_V_of_nonempty {G : DAG V} {W : Finset V}
    (hne : ∃ x ∈ G.V, x ∉ W) {u : V} :
    u ∈ (G.ominus W).V ↔ u ∈ G.V ∧ u ∉ W := by
  classical
  rw [ominus_V_of_nonempty hne, mem_sdiff]

theorem ominus_E_of_nonempty {G : DAG V} {W : Finset V}
    (hne : ∃ x ∈ G.V, x ∉ W) :
    (G.ominus W).E = G.ominusArcs W := by
  classical
  unfold ominus
  split_ifs with h
  · rfl
  · rcases hne with ⟨x, hxV, hxW⟩
    exact (h ⟨x, by simp [hxV, hxW]⟩).elim

/-- The set $\mathfrak{lca}_2(G) = \{v \in V(G) \mid \exists x, y \in \mathrm{leaves}(G),
v = \mathrm{lca}_G(xy)\}$ of vertices of $G$ that occur as the unique LCA of one or two leaves. -/
noncomputable def lca2Verts (G : DAG V) : Finset V := by
  classical
  exact G.V.filter (fun v ↦ ∃ x ∈ G.leaves, ∃ y ∈ G.leaves, G.IsUniqueLCA x y v)

@[simp]
theorem mem_lca2Verts {G : DAG V} {v : V} :
    v ∈ G.lca2Verts ↔ ∃ x ∈ G.leaves, ∃ y ∈ G.leaves, G.IsUniqueLCA x y v := by
  change v ∈ (by
    classical
    exact G.V.filter (fun v ↦ ∃ x ∈ G.leaves, ∃ y ∈ G.leaves, G.IsUniqueLCA x y v)) ↔ _
  classical
  rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨x, _, y, _, h⟩
  exact h.1.1.1.2.1

theorem lca2Verts_subset_V (G : DAG V) : G.lca2Verts ⊆ G.V := by
  intro v hv
  rcases mem_lca2Verts.mp hv with ⟨x, _, y, _, h⟩
  exact h.1.1.1.2.1

/-- The complement $\overline{\mathfrak{lca}}_2(G) = V(G) \setminus \mathfrak{lca}_2(G)$. -/
noncomputable def notLca2Verts (G : DAG V) : Finset V := by
  classical exact G.V \ G.lca2Verts

@[simp]
theorem mem_notLca2Verts {G : DAG V} {v : V} :
    v ∈ G.notLca2Verts ↔ v ∈ G.V ∧ v ∉ G.lca2Verts := by
  change v ∈ (by classical exact G.V \ G.lca2Verts) ↔ _
  classical
  exact mem_sdiff

/-- The cluster family $\mathfrak{C}^{\mathfrak{lca}_2}(G) =
\{\mathtt{C}_G(v) \mid v \in \mathfrak{lca}_2(G)\}$. -/
noncomputable def lca2Clusters (G : DAG V) : Finset (Finset V) := by
  classical exact G.lca2Verts.image G.cluster

@[simp]
theorem mem_lca2Clusters {G : DAG V} {C : Finset V} :
    C ∈ G.lca2Clusters ↔ ∃ v ∈ G.lca2Verts, G.cluster v = C := by
  change C ∈ (by classical exact G.lca2Verts.image G.cluster) ↔ _
  classical
  simp

/-- The 2-regularization $\mathrm{Reg}_2(G) = (G \ominus \overline{\mathfrak{lca}}_2(G))^-$ of a
DAG $G$. -/
noncomputable def reg₂ (G : DAG V) : DAG V :=
  (G.ominus G.notLca2Verts).shortcutFree

/-- Definitional unfolding of `DAG.reg₂`. -/
lemma reg₂_def (G : DAG V) : G.reg₂ = (G.ominus G.notLca2Verts).shortcutFree := rfl

/-! ### 4. Pairwise and Triple LCA Relations -/

/-- The pairwise LCA relation $\trianglelefteq_G$ on $\mathcal{P}_2(\mathrm{leaves}(G))$:
$(ab, xy) \in \trianglelefteq_G$ iff $\mathrm{lca}_G(ab)$ and $\mathrm{lca}_G(xy)$ are well-defined
and $\mathrm{lca}_G(ab) \preceq_G \mathrm{lca}_G(xy)$. -/
noncomputable def lcaRel (G : DAG V) : Finset (Finset V × Finset V) := by
  classical
  exact (pairs2 G.leaves ×ˢ pairs2 G.leaves).filter
    (fun pq ↦ ∃ u v, G.IsSetUniqueLCA pq.1 u ∧ G.IsSetUniqueLCA pq.2 v ∧ G.Anc u v)

@[simp]
theorem mem_lcaRel {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.lcaRel ↔
      p ∈ pairs2 G.leaves ∧ q ∈ pairs2 G.leaves ∧
        ∃ u v, G.IsSetUniqueLCA p u ∧ G.IsSetUniqueLCA q v ∧ G.Anc u v := by
  change (p, q) ∈ (by
    classical
    exact (pairs2 G.leaves ×ˢ pairs2 G.leaves).filter
      (fun pq ↦ ∃ u v, G.IsSetUniqueLCA pq.1 u ∧ G.IsSetUniqueLCA pq.2 v ∧ G.Anc u v)) ↔ _
  classical
  rw [mem_filter, mem_product, and_assoc]

theorem pairSet_mem_lcaRel {G : DAG V} {a b x y : V}
    (ha : a ∈ G.leaves) (hb : b ∈ G.leaves) (hx : x ∈ G.leaves) (hy : y ∈ G.leaves) :
    (pairSet a b, pairSet x y) ∈ G.lcaRel ↔
      ∃ u v, G.IsUniqueLCA a b u ∧ G.IsUniqueLCA x y v ∧ G.Anc u v := by
  rw [mem_lcaRel]
  simp [pairSet_mem_pairs2 ha hb, pairSet_mem_pairs2 hx hy]

/-- The strict pairwise LCA relation $\blacktriangleleft_G$:
$(ab, xy) \in \blacktriangleleft_G$ iff $\mathrm{lca}_G(ab)$ and $\mathrm{lca}_G(xy)$ are
well-defined and $\mathrm{lca}_G(ab) \prec_G \mathrm{lca}_G(xy)$. -/
noncomputable def strictLcaRel (G : DAG V) : Finset (Finset V × Finset V) := by
  classical
  exact (pairs2 G.leaves ×ˢ pairs2 G.leaves).filter
    (fun pq ↦ ∃ u v, G.IsSetUniqueLCA pq.1 u ∧ G.IsSetUniqueLCA pq.2 v ∧ G.StrictAnc u v)

@[simp]
theorem mem_strictLcaRel {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.strictLcaRel ↔
      p ∈ pairs2 G.leaves ∧ q ∈ pairs2 G.leaves ∧
        ∃ u v, G.IsSetUniqueLCA p u ∧ G.IsSetUniqueLCA q v ∧ G.StrictAnc u v := by
  change (p, q) ∈ (by
    classical
    exact (pairs2 G.leaves ×ˢ pairs2 G.leaves).filter
      (fun pq ↦ ∃ u v, G.IsSetUniqueLCA pq.1 u ∧ G.IsSetUniqueLCA pq.2 v ∧ G.StrictAnc u v)) ↔ _
  classical
  rw [mem_filter, mem_product, and_assoc]

/-- The triple-like LCA relation $\trianglelefteq_G^3 =
\{(ab, ac) \in \trianglelefteq_G \mid a, b, c \in \mathrm{leaves}(G) \text{ pairwise
distinct}\}$. -/
noncomputable def lcaRel3 (G : DAG V) : Finset (Finset V × Finset V) := by
  classical
  exact G.lcaRel.filter (fun pq ↦
    ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pq.1 = pairSet a b ∧ pq.2 = pairSet a c)

@[simp]
theorem mem_lcaRel3 {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.lcaRel3 ↔
      (p, q) ∈ G.lcaRel ∧
        ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p = pairSet a b ∧ q = pairSet a c := by
  change (p, q) ∈ (by
    classical
    exact G.lcaRel.filter (fun pq ↦
      ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pq.1 = pairSet a b ∧ pq.2 = pairSet a c)) ↔ _
  classical
  exact mem_filter

/-- The strict triple-like LCA relation $\blacktriangleleft_G^3 =
\{(ab, ac) \in \blacktriangleleft_G \mid a, b, c \in \mathrm{leaves}(G)
\text{ pairwise distinct}\}$. -/
noncomputable def strictLcaRel3 (G : DAG V) : Finset (Finset V × Finset V) := by
  classical
  exact G.strictLcaRel.filter (fun pq ↦
    ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pq.1 = pairSet a b ∧ pq.2 = pairSet a c)

@[simp]
theorem mem_strictLcaRel3 {G : DAG V} {p q : Finset V} :
    (p, q) ∈ G.strictLcaRel3 ↔
      (p, q) ∈ G.strictLcaRel ∧
        ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p = pairSet a b ∧ q = pairSet a c := by
  change (p, q) ∈ (by
    classical
    exact G.strictLcaRel.filter (fun pq ↦
      ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, ∃ c ∈ G.leaves,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pq.1 = pairSet a b ∧ pq.2 = pairSet a c)) ↔ _
  classical
  exact mem_filter

/-- The leaf-augmented triple LCA relation $\trianglelefteq_G^{3,X} =
\trianglelefteq_G^3 \cup \{(xx, xy), (yy, xy) \mid x, y \in X\}$. -/
noncomputable def lcaRel3X (G : DAG V) (X : Finset V) : Finset (Finset V × Finset V) := by
  classical
  exact G.lcaRel3 ∪
    (X ×ˢ X).image (fun xy ↦ (pairSet xy.1 xy.1, pairSet xy.1 xy.2)) ∪
    (X ×ˢ X).image (fun xy ↦ (pairSet xy.2 xy.2, pairSet xy.1 xy.2))

@[simp]
theorem mem_lcaRel3X {G : DAG V} {X : Finset V} {p q : Finset V} :
    (p, q) ∈ G.lcaRel3X X ↔
      (p, q) ∈ G.lcaRel3 ∨
        ∃ x ∈ X, ∃ y ∈ X, p = pairSet x x ∧ q = pairSet x y := by
  change (p, q) ∈ (by
    classical
    exact G.lcaRel3 ∪
      (X ×ˢ X).image (fun xy ↦ (pairSet xy.1 xy.1, pairSet xy.1 xy.2)) ∪
      (X ×ˢ X).image (fun xy ↦ (pairSet xy.2 xy.2, pairSet xy.1 xy.2))) ↔ _
  classical
  simp only [union_assoc, mem_union, mem_image, mem_product, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (h3 | ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩ | ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩)
    · exact Or.inl h3
    · exact Or.inr ⟨x, hx, y, hy, rfl, rfl⟩
    · exact Or.inr ⟨y, hy, x, hx, rfl, pairSet_comm x y⟩
  · rintro (h3 | ⟨x, hx, y, hy, rfl, rfl⟩)
    · exact Or.inl h3
    · exact Or.inr (Or.inl ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩)

end DAG
end HasseAndRegular

/-! ### 5. Class Encoding Predicates -/

section Encoding
variable {V : Type*}

/-- A class $\mathcal{C}$ of DAGs is encoded by $\trianglelefteq$ if
$G \simeq H \iff \trianglelefteq_G = \trianglelefteq_H$ for all $G, H \in \mathcal{C}$. -/
def IsEncodedByRel (C : Set (DAG V)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.lcaRel = H.lcaRel

/-- Definitional unfolding of `IsEncodedByRel`. -/
lemma isEncodedByRel_def (C : Set (DAG V)) :
    IsEncodedByRel C = (∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.lcaRel = H.lcaRel) := rfl

/-- A class $\mathcal{C}$ of DAGs is encoded by $\blacktriangleleft$ if
$G \simeq H \iff \blacktriangleleft_G = \blacktriangleleft_H$ for all $G, H \in \mathcal{C}$. -/
def IsEncodedByStrictRel (C : Set (DAG V)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.strictLcaRel = H.strictLcaRel

/-- Definitional unfolding of `IsEncodedByStrictRel`. -/
lemma isEncodedByStrictRel_def (C : Set (DAG V)) :
    IsEncodedByStrictRel C = (∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.strictLcaRel = H.strictLcaRel) := rfl

/-- A class $\mathcal{C}$ of DAGs is encoded by $\trianglelefteq^3$ if
$G \simeq H \iff \trianglelefteq_G^3 = \trianglelefteq_H^3$ for all $G, H \in \mathcal{C}$. -/
def IsEncodedByRel3 (C : Set (DAG V)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.lcaRel3 = H.lcaRel3

/-- Definitional unfolding of `IsEncodedByRel3`. -/
lemma isEncodedByRel3_def (C : Set (DAG V)) :
    IsEncodedByRel3 C = (∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.lcaRel3 = H.lcaRel3) := rfl

/-- A class $\mathcal{C}$ of DAGs is encoded by $\blacktriangleleft^3$ if
$G \simeq H \iff \blacktriangleleft_G^3 = \blacktriangleleft_H^3$ for all
$G, H \in \mathcal{C}$. -/
def IsEncodedByStrictRel3 (C : Set (DAG V)) : Prop :=
  ∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.strictLcaRel3 = H.strictLcaRel3

/-- Definitional unfolding of `IsEncodedByStrictRel3`. -/
lemma isEncodedByStrictRel3_def (C : Set (DAG V)) :
    IsEncodedByStrictRel3 C =
      (∀ G ∈ C, ∀ H ∈ C, G.Iso H ↔ G.strictLcaRel3 = H.strictLcaRel3) := rfl

end Encoding
end Papers.arxiv_2606_16963
