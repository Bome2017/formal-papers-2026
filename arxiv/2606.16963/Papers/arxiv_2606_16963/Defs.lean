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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions for Encoding Phylogenetic Networks with Least Common Ancestor Constraints

This module defines the foundational set-theoretic, DAG, ancestor, LCA, and structural network
class predicates from Marc Hellmuth, Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic
Networks with Least Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Sets, relations, and clustering systems**:
   1- and 2-element leaf subsets `pairSet` and `pairs2` ($\mathcal{P}_2(X)$), relation support
   `relSupport` ($\mathrm{supp}_R$) and augmented support `relSupportPlus` ($\mathrm{supp}_R^+$),
   clustering systems `IsClusterFamily`, closed clustering systems `IsClosedClusterFamily`,
   inclusion-minimal clusters `IsMinimalCluster` and `IsUniqueMinimalCluster`, binary clustering
   systems `IsBinaryClusterFamily`, overlapping sets `SetsOverlap`, hierarchies `IsHierarchy`,
   weak hierarchies `IsWeakHierarchy`, and property (L) `HasPropertyL`.
2. **Directed acyclic graphs, degrees, ancestors, and LCAs**:
   finite directed acyclic graphs `DAG α` (with canonical bridge `DAG.toDigraph` to
   `PaperLib.Combinatorics.Digraph.Acyclic`), out- and in-neighborhoods `DAG.outNeighbors`,
   `DAG.inNeighbors`, `DAG.outdeg`, `DAG.indeg`, `DAG.IsLeaf`, `DAG.leaves`, `DAG.IsOn`,
   `DAG.IsRoot`, `DAG.roots`, `DAG.IsHybrid`, `DAG.IsTreeVertex`, ancestor order `DAG.Anc`
   ($\preceq_G$) and strict ancestor order `DAG.StrictAnc` ($\prec_G$), and common/least common
   ancestors (`DAG.IsCommonAnc`, `DAG.IsLCA`, `DAG.IsUniqueLCA`, `DAG.HasUniqueLCA`, and their
   set-indexed counterparts `DAG.IsSetCommonAnc`, `DAG.IsSetLCA`, `DAG.IsSetUniqueLCA`).
3. **Structural properties**:
   `DAG.IsPhylogenetic`, `DAG.IsStrongPhylogenetic`, `DAG.IsSeparated`, `DAG.IsBinary`,
   `DAG.IsTwoLCARelevant`, `DAG.HasTwoLCAProperty`, `DAG.IsShortcut`, `DAG.IsShortcutFree`,
   `DAG.IsTreeChild`, `DAG.IsNormal`, `DAG.IsNetwork`, `DAG.IsTree`,
   `DAG.IsUndirectedConnected`, `DAG.IsBiconnectedSet`, `DAG.IsBiconnectedComponent`,
   `DAG.IsMaximalIn`, and `DAG.IsLevelOne`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`): `\label{sec:prelim}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Function Relation

/-! ### 1. Leaf Pairs, Relation Support, and Clustering Systems -/

section PairsAndClusters
variable {V : Type*}

/-- The 1- or 2-element subset $ab = \{a, b\}$ of leaves. -/
noncomputable def pairSet (a b : V) : Finset V := by
  classical exact {a, b}

/-- Definitional unfolding of `pairSet`. -/
lemma pairSet_def [DecidableEq V] (a b : V) : pairSet a b = ({a, b} : Finset V) := by
  unfold pairSet
  congr
  exact Subsingleton.elim _ _

@[simp]
theorem mem_pairSet {a b x : V} : x ∈ pairSet a b ↔ x = a ∨ x = b := by
  classical
  rw [pairSet_def, mem_insert, mem_singleton]

theorem pairSet_comm (a b : V) : pairSet a b = pairSet b a := by
  ext x
  simp [or_comm]

@[simp]
theorem pairSet_self (a : V) : pairSet a a = {a} := by
  ext x
  simp

@[simp]
theorem pairSet_nonempty (a b : V) : (pairSet a b).Nonempty :=
  ⟨a, by simp⟩

theorem card_pairSet_le_two (a b : V) : (pairSet a b).card ≤ 2 := by
  classical
  rw [pairSet_def]
  exact card_le_two

@[simp]
theorem pairSet_eq_singleton_iff {a b c : V} :
    pairSet a b = {c} ↔ a = c ∧ b = c := by
  constructor
  · intro h
    have ha : a ∈ ({c} : Finset V) := h ▸ by simp
    have hb : b ∈ ({c} : Finset V) := h ▸ by simp
    exact ⟨mem_singleton.mp ha, mem_singleton.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    exact pairSet_self _

/-- The set system $\mathcal{P}_2(X) = \{\{a, b\} \mid a, b \in X\}$ of all 1- and 2-element
subsets of $X$. -/
noncomputable def pairs2 (X : Finset V) : Finset (Finset V) := by
  classical exact (X ×ˢ X).image (fun p ↦ pairSet p.1 p.2)

@[simp]
theorem mem_pairs2 {X : Finset V} {p : Finset V} :
    p ∈ pairs2 X ↔ ∃ a ∈ X, ∃ b ∈ X, pairSet a b = p := by
  change p ∈ (by classical exact (X ×ˢ X).image (fun p ↦ pairSet p.1 p.2)) ↔ _
  classical
  simp only [mem_image, mem_product, Prod.exists]
  tauto

theorem pairSet_mem_pairs2 {X : Finset V} {a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    pairSet a b ∈ pairs2 X :=
  mem_pairs2.mpr ⟨a, ha, b, hb, rfl⟩

theorem subset_of_mem_pairs2 {X : Finset V} {p : Finset V} (hp : p ∈ pairs2 X) :
    p ⊆ X := by
  rcases mem_pairs2.mp hp with ⟨a, ha, b, hb, rfl⟩
  intro x hx
  rcases mem_pairSet.mp hx with rfl | rfl <;> assumption

theorem nonempty_of_mem_pairs2 {X : Finset V} {p : Finset V} (hp : p ∈ pairs2 X) :
    p.Nonempty := by
  rcases mem_pairs2.mp hp with ⟨a, _, b, _, rfl⟩
  exact pairSet_nonempty a b

theorem card_pairs2_le (X : Finset V) : (pairs2 X).card ≤ X.card ^ 2 := by
  classical
  calc
    (pairs2 X).card ≤ (X ×ˢ X).card := card_image_le
    _ = X.card ^ 2 := by rw [card_product, sq]

/-- The support $\mathrm{supp}_R = \{p \mid \exists q, (p, q) \in R \lor (q, p) \in R\}$ of a
finite binary relation $R$. -/
noncomputable def relSupport {α : Type*} (R : Finset (α × α)) : Finset α := by
  classical exact R.image Prod.fst ∪ R.image Prod.snd

@[simp]
theorem mem_relSupport {α : Type*} {R : Finset (α × α)} {p : α} :
    p ∈ relSupport R ↔ ∃ q, (p, q) ∈ R ∨ (q, p) ∈ R := by
  change p ∈ (by classical exact R.image Prod.fst ∪ R.image Prod.snd) ↔ _
  classical
  simp only [mem_union, mem_image, Prod.exists]
  constructor
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨b, Or.inl hab⟩
    · exact ⟨a, Or.inr hab⟩
  · rintro ⟨q, hpq | hqp⟩
    · exact Or.inl ⟨p, q, hpq, rfl⟩
    · exact Or.inr ⟨q, p, hqp, rfl⟩

theorem fst_mem_relSupport {α : Type*} {R : Finset (α × α)} {p q : α}
    (h : (p, q) ∈ R) : p ∈ relSupport R :=
  mem_relSupport.mpr ⟨q, Or.inl h⟩

theorem snd_mem_relSupport {α : Type*} {R : Finset (α × α)} {p q : α}
    (h : (p, q) ∈ R) : q ∈ relSupport R :=
  mem_relSupport.mpr ⟨p, Or.inr h⟩

/-- The augmented support $\mathrm{supp}_R^+ = \mathrm{supp}_R \cup \{xx \mid x \in X\}$. -/
noncomputable def relSupportPlus (X : Finset V) (R : Finset (Finset V × Finset V)) :
    Finset (Finset V) := by
  classical exact relSupport R ∪ X.image (fun x ↦ pairSet x x)

@[simp]
theorem mem_relSupportPlus {X : Finset V} {R : Finset (Finset V × Finset V)} {p : Finset V} :
    p ∈ relSupportPlus X R ↔ p ∈ relSupport R ∨ ∃ x ∈ X, pairSet x x = p := by
  change p ∈ (by classical exact relSupport R ∪ X.image (fun x ↦ pairSet x x)) ↔ _
  classical
  simp

/-- A set family $\mathfrak{C}$ on $X$ is a clustering system if every $C \in \mathfrak{C}$ is a
subset of $X$, $\{x\} \in \mathfrak{C}$ for all $x \in X$, $\emptyset \notin \mathfrak{C}$, and
$X \in \mathfrak{C}$. -/
def IsClusterFamily (X : Finset V) (C : Finset (Finset V)) : Prop :=
  (∀ A ∈ C, A ⊆ X) ∧ (∀ x ∈ X, ({x} : Finset V) ∈ C) ∧ (∅ : Finset V) ∉ C ∧ X ∈ C

/-- Definitional unfolding of `IsClusterFamily`. -/
lemma isClusterFamily_def (X : Finset V) (C : Finset (Finset V)) :
    IsClusterFamily X C =
      ((∀ A ∈ C, A ⊆ X) ∧ (∀ x ∈ X, ({x} : Finset V) ∈ C) ∧ (∅ : Finset V) ∉ C ∧ X ∈ C) := rfl

theorem isClusterFamily_iff {X : Finset V} {C : Finset (Finset V)} :
    IsClusterFamily X C ↔
      (∀ A ∈ C, A ⊆ X) ∧ (∀ x ∈ X, ({x} : Finset V) ∈ C) ∧ (∅ : Finset V) ∉ C ∧ X ∈ C := .rfl

/-- A clustering system $\mathfrak{C}$ on $X$ is closed if $A \cap B \in \mathfrak{C}$ for all
$A, B \in \mathfrak{C}$ with $A \cap B \neq \emptyset$. -/
def IsClosedClusterFamily [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) : Prop :=
  IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty → A ∩ B ∈ C

/-- Definitional unfolding of `IsClosedClusterFamily`. -/
lemma isClosedClusterFamily_def [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) :
    IsClosedClusterFamily X C =
      (IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty → A ∩ B ∈ C) := rfl

theorem isClosedClusterFamily_iff [DecidableEq V] {X : Finset V} {C : Finset (Finset V)} :
    IsClosedClusterFamily X C ↔
      IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, (A ∩ B).Nonempty → A ∩ B ∈ C := .rfl

/-- $M$ is an inclusion-minimal cluster in $\mathfrak{C}$ containing $S$. -/
def IsMinimalCluster (C : Finset (Finset V)) (S M : Finset V) : Prop :=
  M ∈ C ∧ S ⊆ M ∧ ∀ M' ∈ C, S ⊆ M' → M' ⊆ M → M' = M

/-- Definitional unfolding of `IsMinimalCluster`. -/
lemma isMinimalCluster_def (C : Finset (Finset V)) (S M : Finset V) :
    IsMinimalCluster C S M = (M ∈ C ∧ S ⊆ M ∧ ∀ M' ∈ C, S ⊆ M' → M' ⊆ M → M' = M) := rfl

theorem isMinimalCluster_iff {C : Finset (Finset V)} {S M : Finset V} :
    IsMinimalCluster C S M ↔ M ∈ C ∧ S ⊆ M ∧ ∀ M' ∈ C, S ⊆ M' → M' ⊆ M → M' = M := .rfl

/-- $M$ is the unique inclusion-minimal cluster in $\mathfrak{C}$ containing $S$. -/
def IsUniqueMinimalCluster (C : Finset (Finset V)) (S M : Finset V) : Prop :=
  IsMinimalCluster C S M ∧ ∀ M', IsMinimalCluster C S M' → M' = M

/-- Definitional unfolding of `IsUniqueMinimalCluster`. -/
lemma isUniqueMinimalCluster_def (C : Finset (Finset V)) (S M : Finset V) :
    IsUniqueMinimalCluster C S M =
      (IsMinimalCluster C S M ∧ ∀ M', IsMinimalCluster C S M' → M' = M) := rfl

theorem isUniqueMinimalCluster_iff {C : Finset (Finset V)} {S M : Finset V} :
    IsUniqueMinimalCluster C S M ↔
      IsMinimalCluster C S M ∧ ∀ M', IsMinimalCluster C S M' → M' = M := .rfl

/-- A clustering system $\mathfrak{C}$ on $X$ is binary if every pair $\{x, y\} \subseteq X$ has a
unique inclusion-minimal cluster containing it, and every cluster $M \in \mathfrak{C}$ is the
unique inclusion-minimal cluster containing $\{x, y\}$ for some $x, y \in M$. -/
def IsBinaryClusterFamily (X : Finset V) (C : Finset (Finset V)) : Prop :=
  IsClusterFamily X C ∧
    (∀ x ∈ X, ∀ y ∈ X, ∃ M, IsUniqueMinimalCluster C (pairSet x y) M) ∧
    (∀ M ∈ C, ∃ x ∈ M, ∃ y ∈ M, IsUniqueMinimalCluster C (pairSet x y) M)

/-- Definitional unfolding of `IsBinaryClusterFamily`. -/
lemma isBinaryClusterFamily_def (X : Finset V) (C : Finset (Finset V)) :
    IsBinaryClusterFamily X C =
      (IsClusterFamily X C ∧
        (∀ x ∈ X, ∀ y ∈ X, ∃ M, IsUniqueMinimalCluster C (pairSet x y) M) ∧
        (∀ M ∈ C, ∃ x ∈ M, ∃ y ∈ M, IsUniqueMinimalCluster C (pairSet x y) M)) := rfl

theorem isBinaryClusterFamily_iff {X : Finset V} {C : Finset (Finset V)} :
    IsBinaryClusterFamily X C ↔
      IsClusterFamily X C ∧
        (∀ x ∈ X, ∀ y ∈ X, ∃ M, IsUniqueMinimalCluster C (pairSet x y) M) ∧
        (∀ M ∈ C, ∃ x ∈ M, ∃ y ∈ M, IsUniqueMinimalCluster C (pairSet x y) M) := .rfl

/-- Two sets $A$ and $B$ overlap if $A \cap B \notin \{\emptyset, A, B\}$. -/
def SetsOverlap [DecidableEq V] (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ A ∩ B ≠ A ∧ A ∩ B ≠ B

/-- Definitional unfolding of `SetsOverlap`. -/
lemma setsOverlap_def [DecidableEq V] (A B : Finset V) :
    SetsOverlap A B = ((A ∩ B).Nonempty ∧ A ∩ B ≠ A ∧ A ∩ B ≠ B) := rfl

theorem setsOverlap_iff [DecidableEq V] {A B : Finset V} :
    SetsOverlap A B ↔ (A ∩ B).Nonempty ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A := by
  rw [setsOverlap_def, Ne, Ne, inter_eq_left, inter_eq_right]

theorem setsOverlap_comm [DecidableEq V] {A B : Finset V} :
    SetsOverlap A B ↔ SetsOverlap B A := by
  rw [setsOverlap_iff, setsOverlap_iff, inter_comm, and_congr_right_iff]
  intro _
  exact and_comm

/-- A clustering system $\mathfrak{C}$ on $X$ is a hierarchy if it contains no overlapping sets. -/
def IsHierarchy [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) : Prop :=
  IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, ¬ SetsOverlap A B

/-- Definitional unfolding of `IsHierarchy`. -/
lemma isHierarchy_def [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) :
    IsHierarchy X C = (IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, ¬ SetsOverlap A B) := rfl

theorem isHierarchy_iff [DecidableEq V] {X : Finset V} {C : Finset (Finset V)} :
    IsHierarchy X C ↔ IsClusterFamily X C ∧ ∀ A ∈ C, ∀ B ∈ C, ¬ SetsOverlap A B := .rfl

/-- A clustering system $\mathfrak{C}$ on $X$ is a weak hierarchy if
$C_1 \cap C_2 \cap C_3 \in \{C_1 \cap C_2, C_1 \cap C_3, C_2 \cap C_3\}$ for all
$C_1, C_2, C_3 \in \mathfrak{C}$. -/
def IsWeakHierarchy [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) : Prop :=
  IsClusterFamily X C ∧
    ∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C,
      C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₂ ∨ C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₃ ∨ C₁ ∩ C₂ ∩ C₃ = C₂ ∩ C₃

/-- Definitional unfolding of `IsWeakHierarchy`. -/
lemma isWeakHierarchy_def [DecidableEq V] (X : Finset V) (C : Finset (Finset V)) :
    IsWeakHierarchy X C =
      (IsClusterFamily X C ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C,
          C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₂ ∨ C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₃ ∨ C₁ ∩ C₂ ∩ C₃ = C₂ ∩ C₃) := rfl

theorem isWeakHierarchy_iff [DecidableEq V] {X : Finset V} {C : Finset (Finset V)} :
    IsWeakHierarchy X C ↔
      IsClusterFamily X C ∧
        ∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C,
          C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₂ ∨ C₁ ∩ C₂ ∩ C₃ = C₁ ∩ C₃ ∨ C₁ ∩ C₂ ∩ C₃ = C₂ ∩ C₃ := .rfl

/-- Property (L): for all $C_1, C_2, C_3 \in \mathfrak{C}$, if $C_1$
overlaps both $C_2$ and $C_3$, then $C_1 \cap C_2 = C_1 \cap C_3$. -/
def HasPropertyL [DecidableEq V] (C : Finset (Finset V)) : Prop :=
  ∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C, SetsOverlap C₁ C₂ → SetsOverlap C₁ C₃ → C₁ ∩ C₂ = C₁ ∩ C₃

/-- Definitional unfolding of `HasPropertyL`. -/
lemma hasPropertyL_def [DecidableEq V] (C : Finset (Finset V)) :
    HasPropertyL C =
      (∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C,
        SetsOverlap C₁ C₂ → SetsOverlap C₁ C₃ → C₁ ∩ C₂ = C₁ ∩ C₃) := rfl

theorem hasPropertyL_iff [DecidableEq V] {C : Finset (Finset V)} :
    HasPropertyL C ↔
      ∀ C₁ ∈ C, ∀ C₂ ∈ C, ∀ C₃ ∈ C,
        SetsOverlap C₁ C₂ → SetsOverlap C₁ C₃ → C₁ ∩ C₂ = C₁ ∩ C₃ := .rfl

end PairsAndClusters

/-! ### 2. Directed Acyclic Graphs, Degrees, Ancestors, and LCAs -/

/-- A finite directed acyclic graph (DAG) $G = (V, E)$ with non-empty vertex set $V(G)$ and
arc set $E(G) \subseteq V(G) \times V(G)$ without directed cycles. -/
@[ext]
structure DAG (α : Type*) where
  /-- The finite vertex set $V(G)$. -/
  V : Finset α
  /-- The finite set of directed arcs $E(G) \subseteq V(G) \times V(G)$. -/
  E : Finset (α × α)
  /-- The vertex set $V(G)$ is non-empty. -/
  v_nonempty : V.Nonempty
  /-- Every arc in $E(G)$ has both endpoints in $V(G)$. -/
  edges_valid : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V
  /-- $G$ has no directed cycles. -/
  acyclic : ∀ v ∈ V, ¬ TransGen (fun u w ↦ (u, w) ∈ E) v v

namespace DAG
section Basic
variable {V : Type*}

/-- Canonical conversion of a finite `DAG V` to a `Digraph G.V` from `PaperLib`. -/
def toDigraph (G : DAG V) : Digraph G.V where
  Adj u v := (u.1, v.1) ∈ G.E

/-- Definitional unfolding of `DAG.toDigraph`. -/
lemma toDigraph_def (G : DAG V) :
    G.toDigraph = { Adj := fun u v ↦ (u.1, v.1) ∈ G.E } := rfl

@[simp]
theorem toDigraph_adj (G : DAG V) (u v : G.V) :
    G.toDigraph.Adj u v ↔ (u.1, v.1) ∈ G.E := .rfl

/-- Every `G : DAG V` induces an acyclic `Digraph G.V`. -/
theorem toDigraph_isAcyclic (G : DAG V) : G.toDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hv
  have hSub : ∀ a b : G.V, TransGen G.toDigraph.Adj a b →
      TransGen (fun u w ↦ (u, w) ∈ G.E) a.1 b.1 := by
    intro a b h
    induction h with
    | single hab => exact TransGen.single hab
    | tail _ hbc ih => exact TransGen.tail ih hbc
  exact G.acyclic v.1 v.2 (hSub v v hv)

theorem fst_mem_V (G : DAG V) {u w : V} (h : (u, w) ∈ G.E) : u ∈ G.V :=
  (G.edges_valid (u, w) h).1

theorem snd_mem_V (G : DAG V) {u w : V} (h : (u, w) ∈ G.E) : w ∈ G.V :=
  (G.edges_valid (u, w) h).2

theorem not_mem_E_self (G : DAG V) (v : V) : (v, v) ∉ G.E := by
  intro h
  exact G.acyclic v (G.fst_mem_V h) (TransGen.single h)

/-- The set of children $\{u \in V(G) \mid (v, u) \in E(G)\}$ of a vertex $v$ in $G$. -/
noncomputable def outNeighbors (G : DAG V) (v : V) : Finset V := by
  classical exact G.V.filter (fun u ↦ (v, u) ∈ G.E)

@[simp]
theorem mem_outNeighbors {G : DAG V} {v u : V} :
    u ∈ G.outNeighbors v ↔ (v, u) ∈ G.E := by
  change u ∈ (by classical exact G.V.filter (fun u ↦ (v, u) ∈ G.E)) ↔ _
  classical
  simp only [mem_filter, and_iff_right_iff_imp]
  exact G.snd_mem_V

/-- The set of parents $\mathrm{par}_G(v) = \{u \in V(G) \mid (u, v) \in E(G)\}$ of $v$ in $G$. -/
noncomputable def inNeighbors (G : DAG V) (v : V) : Finset V := by
  classical exact G.V.filter (fun u ↦ (u, v) ∈ G.E)

@[simp]
theorem mem_inNeighbors {G : DAG V} {v u : V} :
    u ∈ G.inNeighbors v ↔ (u, v) ∈ G.E := by
  change u ∈ (by classical exact G.V.filter (fun u ↦ (u, v) ∈ G.E)) ↔ _
  classical
  simp only [mem_filter, and_iff_right_iff_imp]
  exact G.fst_mem_V

/-- The out-degree $\mathrm{outdeg}_G(v) = |\{u \in V(G) \mid (v, u) \in E(G)\}|$. -/
noncomputable def outdeg (G : DAG V) (v : V) : ℕ := (G.outNeighbors v).card

/-- Definitional unfolding of `DAG.outdeg`. -/
lemma outdeg_def (G : DAG V) (v : V) : G.outdeg v = (G.outNeighbors v).card := rfl

/-- The in-degree $\mathrm{indeg}_G(v) = |\{u \in V(G) \mid (u, v) \in E(G)\}|$. -/
noncomputable def indeg (G : DAG V) (v : V) : ℕ := (G.inNeighbors v).card

/-- Definitional unfolding of `DAG.indeg`. -/
lemma indeg_def (G : DAG V) (v : V) : G.indeg v = (G.inNeighbors v).card := rfl

/-- A vertex $v$ in $G$ is a leaf if $v \in V(G)$ and $\mathrm{outdeg}_G(v) = 0$. -/
def IsLeaf (G : DAG V) (v : V) : Prop := v ∈ G.V ∧ G.outdeg v = 0

/-- Definitional unfolding of `DAG.IsLeaf`. -/
lemma isLeaf_def (G : DAG V) (v : V) : G.IsLeaf v = (v ∈ G.V ∧ G.outdeg v = 0) := rfl

theorem isLeaf_iff {G : DAG V} {v : V} :
    G.IsLeaf v ↔ v ∈ G.V ∧ ∀ u, (v, u) ∉ G.E := by
  simp [isLeaf_def, outdeg_def, card_eq_zero, Finset.ext_iff]

/-- The leaf set of $G$, consisting of all vertices $v \in V(G)$ with $\mathrm{outdeg}_G(v) = 0$. -/
noncomputable def leaves (G : DAG V) : Finset V := by
  classical exact G.V.filter (fun v ↦ G.outdeg v = 0)

@[simp]
theorem mem_leaves {G : DAG V} {v : V} : v ∈ G.leaves ↔ G.IsLeaf v := by
  change v ∈ (by classical exact G.V.filter (fun v ↦ G.outdeg v = 0)) ↔ _
  classical
  simp [isLeaf_def]

theorem leaves_subset_V (G : DAG V) : G.leaves ⊆ G.V := by
  intro x hx
  exact (mem_leaves.mp hx).1

/-- $G$ is a DAG on $X$ if its leaf set is $X$. -/
def IsOn (G : DAG V) (X : Finset V) : Prop := G.leaves = X

/-- Definitional unfolding of `DAG.IsOn`. -/
lemma isOn_def (G : DAG V) (X : Finset V) : G.IsOn X = (G.leaves = X) := rfl

theorem isOn_iff {G : DAG V} {X : Finset V} : G.IsOn X ↔ G.leaves = X := .rfl

/-- A vertex $v$ in $G$ is a root if $v \in V(G)$ and $\mathrm{indeg}_G(v) = 0$. -/
def IsRoot (G : DAG V) (v : V) : Prop := v ∈ G.V ∧ G.indeg v = 0

/-- Definitional unfolding of `DAG.IsRoot`. -/
lemma isRoot_def (G : DAG V) (v : V) : G.IsRoot v = (v ∈ G.V ∧ G.indeg v = 0) := rfl

theorem isRoot_iff {G : DAG V} {v : V} :
    G.IsRoot v ↔ v ∈ G.V ∧ ∀ u, (u, v) ∉ G.E := by
  simp [isRoot_def, indeg_def, card_eq_zero, Finset.ext_iff]

/-- The set of roots of $G$, consisting of all vertices $v \in V(G)$ with
$\mathrm{indeg}_G(v) = 0$. -/
noncomputable def roots (G : DAG V) : Finset V := by
  classical exact G.V.filter (fun v ↦ G.indeg v = 0)

@[simp]
theorem mem_roots {G : DAG V} {v : V} : v ∈ G.roots ↔ G.IsRoot v := by
  change v ∈ (by classical exact G.V.filter (fun v ↦ G.indeg v = 0)) ↔ _
  classical
  simp [isRoot_def]

theorem roots_subset_V (G : DAG V) : G.roots ⊆ G.V := by
  intro x hx
  exact (mem_roots.mp hx).1

/-- A vertex $v$ in $G$ is a hybrid vertex if $v \in V(G)$ and $\mathrm{indeg}_G(v) \ge 2$. -/
def IsHybrid (G : DAG V) (v : V) : Prop := v ∈ G.V ∧ 2 ≤ G.indeg v

/-- Definitional unfolding of `DAG.IsHybrid`. -/
lemma isHybrid_def (G : DAG V) (v : V) : G.IsHybrid v = (v ∈ G.V ∧ 2 ≤ G.indeg v) := rfl

theorem isHybrid_iff {G : DAG V} {v : V} : G.IsHybrid v ↔ v ∈ G.V ∧ 2 ≤ G.indeg v := .rfl

/-- A vertex $v$ in $G$ is a tree vertex if $v \in V(G)$ and $\mathrm{indeg}_G(v) \le 1$. -/
def IsTreeVertex (G : DAG V) (v : V) : Prop := v ∈ G.V ∧ G.indeg v ≤ 1

/-- Definitional unfolding of `DAG.IsTreeVertex`. -/
lemma isTreeVertex_def (G : DAG V) (v : V) :
    G.IsTreeVertex v = (v ∈ G.V ∧ G.indeg v ≤ 1) := rfl

theorem isTreeVertex_iff {G : DAG V} {v : V} :
    G.IsTreeVertex v ↔ v ∈ G.V ∧ G.indeg v ≤ 1 := .rfl

/-- Ancestor relation $v \preceq_G u$: $v$ is a descendant of $u$ (and $u$ is an ancestor of $v$),
meaning $v, u \in V(G)$ and there is a directed path from $u$ to $v$ in $G$. -/
def Anc (G : DAG V) (v u : V) : Prop :=
  v ∈ G.V ∧ u ∈ G.V ∧ ReflTransGen (fun a b ↦ (a, b) ∈ G.E) u v

/-- Definitional unfolding of `DAG.Anc`. -/
lemma anc_def (G : DAG V) (v u : V) :
    G.Anc v u = (v ∈ G.V ∧ u ∈ G.V ∧ ReflTransGen (fun a b ↦ (a, b) ∈ G.E) u v) := rfl

theorem anc_iff {G : DAG V} {v u : V} :
    G.Anc v u ↔ v ∈ G.V ∧ u ∈ G.V ∧ ReflTransGen (fun a b ↦ (a, b) ∈ G.E) u v := .rfl

/-- Strict ancestor relation $v \prec_G u$: $v \preceq_G u$ and $v \neq u$. -/
def StrictAnc (G : DAG V) (v u : V) : Prop :=
  G.Anc v u ∧ v ≠ u

/-- Definitional unfolding of `DAG.StrictAnc`. -/
lemma strictAnc_def (G : DAG V) (v u : V) :
    G.StrictAnc v u = (G.Anc v u ∧ v ≠ u) := rfl

theorem strictAnc_iff {G : DAG V} {v u : V} :
    G.StrictAnc v u ↔ G.Anc v u ∧ v ≠ u := .rfl

theorem anc_left_mem {G : DAG V} {v u : V} (h : G.Anc v u) : v ∈ G.V := h.1

theorem anc_right_mem {G : DAG V} {v u : V} (h : G.Anc v u) : u ∈ G.V := h.2.1

@[simp]
theorem anc_refl {G : DAG V} {v : V} (hv : v ∈ G.V) : G.Anc v v :=
  ⟨hv, hv, ReflTransGen.refl⟩

theorem anc_of_mem_E {G : DAG V} {u v : V} (h : (u, v) ∈ G.E) : G.Anc v u :=
  ⟨G.snd_mem_V h, G.fst_mem_V h, ReflTransGen.single h⟩

theorem strictAnc_of_mem_E {G : DAG V} {u v : V} (h : (u, v) ∈ G.E) : G.StrictAnc v u :=
  ⟨G.anc_of_mem_E h, fun hvu ↦ G.not_mem_E_self u (hvu ▸ h)⟩

theorem anc_trans {G : DAG V} {w v u : V} (hwv : G.Anc w v) (hvu : G.Anc v u) :
    G.Anc w u :=
  ⟨hwv.1, hvu.2.1, hvu.2.2.trans hwv.2.2⟩

theorem strictAnc_iff_transGen {G : DAG V} {v u : V} :
    G.StrictAnc v u ↔ v ∈ G.V ∧ u ∈ G.V ∧ TransGen (fun a b ↦ (a, b) ∈ G.E) u v := by
  rw [strictAnc_iff, anc_iff, reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨⟨hv, hu, rfl | htr⟩, hne⟩
    · exact (hne rfl).elim
    · exact ⟨hv, hu, htr⟩
  · rintro ⟨hv, hu, htr⟩
    refine ⟨⟨hv, hu, Or.inr htr⟩, ?_⟩
    rintro rfl
    exact G.acyclic v hv htr

theorem anc_antisymm {G : DAG V} {v u : V} (hvu : G.Anc v u) (huv : G.Anc u v) :
    v = u := by
  by_contra hne
  have h1 : TransGen (fun a b ↦ (a, b) ∈ G.E) u v :=
    (strictAnc_iff_transGen.mp ⟨hvu, hne⟩).2.2
  have h2 : TransGen (fun a b ↦ (a, b) ∈ G.E) v u :=
    (strictAnc_iff_transGen.mp ⟨huv, Ne.symm hne⟩).2.2
  exact G.acyclic u hvu.2.1 (h1.trans h2)

theorem strictAnc_irrefl (G : DAG V) (v : V) : ¬ G.StrictAnc v v :=
  fun h ↦ h.2 rfl

theorem strictAnc_asymm {G : DAG V} {v u : V} (h : G.StrictAnc v u) : ¬ G.StrictAnc u v :=
  fun h' ↦ h.2 (G.anc_antisymm h.1 h'.1)

theorem strictAnc_of_strictAnc_of_anc {G : DAG V} {w v u : V}
    (hwv : G.StrictAnc w v) (hvu : G.Anc v u) : G.StrictAnc w u :=
  ⟨G.anc_trans hwv.1 hvu, fun hwu ↦ hwv.2 (G.anc_antisymm hwv.1 (hwu ▸ hvu))⟩

theorem strictAnc_of_anc_of_strictAnc {G : DAG V} {w v u : V}
    (hwv : G.Anc w v) (hvu : G.StrictAnc v u) : G.StrictAnc w u :=
  ⟨G.anc_trans hwv hvu.1, fun hwu ↦ hvu.2 (G.anc_antisymm hvu.1 (hwu ▸ hwv))⟩

theorem strictAnc_trans {G : DAG V} {w v u : V}
    (hwv : G.StrictAnc w v) (hvu : G.StrictAnc v u) : G.StrictAnc w u :=
  G.strictAnc_of_strictAnc_of_anc hwv hvu.1

/-- Every vertex in a finite DAG has a leaf descendant. -/
theorem exists_leaf_anc (G : DAG V) {v : V} (hv : v ∈ G.V) :
    ∃ x ∈ G.leaves, G.Anc x v := by
  classical
  have hne : (G.V.filter (fun u ↦ G.Anc u v)).Nonempty :=
    ⟨v, mem_filter.mpr ⟨hv, G.anc_refl hv⟩⟩
  obtain ⟨x, hx, hmin⟩ :=
    (G.V.filter (fun u ↦ G.Anc u v)).exists_minimalFor
      (fun u ↦ (G.V.filter (fun w ↦ G.Anc w u)).card) hne
  rcases mem_filter.mp hx with ⟨hxV, hxv⟩
  refine ⟨x, ?_, hxv⟩
  rw [mem_leaves, isLeaf_iff]
  refine ⟨hxV, fun u hxu ↦ ?_⟩
  have huv : G.Anc u v := G.anc_trans (G.anc_of_mem_E hxu) hxv
  have huF : u ∈ G.V.filter (fun w ↦ G.Anc w v) :=
    mem_filter.mpr ⟨G.snd_mem_V hxu, huv⟩
  have hssub : G.V.filter (fun w ↦ G.Anc w u) ⊂ G.V.filter (fun w ↦ G.Anc w x) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · rcases mem_filter.mp hw with ⟨hwV, hwu⟩
      exact mem_filter.mpr ⟨hwV, G.anc_trans hwu (G.anc_of_mem_E hxu)⟩
    · have hx_in : x ∈ G.V.filter (fun w ↦ G.Anc w u) := by
        rw [heq]
        exact mem_filter.mpr ⟨hxV, G.anc_refl hxV⟩
      have hxu' : G.Anc x u := (mem_filter.mp hx_in).2
      exact (G.strictAnc_of_mem_E hxu).2 (G.anc_antisymm (G.anc_of_mem_E hxu) hxu')
  exact Nat.not_lt.mpr (hmin huF (card_lt_card hssub).le) (card_lt_card hssub)

/-- The leaf set of any finite DAG is non-empty. -/
theorem leaves_nonempty (G : DAG V) : G.leaves.Nonempty := by
  rcases G.v_nonempty with ⟨v, hv⟩
  rcases G.exists_leaf_anc hv with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

theorem isLeaf_iff_forall_anc_eq {G : DAG V} {v : V} (hv : v ∈ G.V) :
    v ∈ G.leaves ↔ ∀ u, G.Anc u v → u = v := by
  rw [mem_leaves, isLeaf_iff]
  refine ⟨fun ⟨_, hno⟩ u huv ↦ ?_, fun h ↦ ⟨hv, fun u hvu ↦ ?_⟩⟩
  · by_contra hne
    have htr := (strictAnc_iff_transGen.mp ⟨huv, hne⟩).2.2
    rcases TransGen.head'_iff.mp htr with ⟨w, hvw, _⟩
    exact hno w hvw
  · exact (G.strictAnc_of_mem_E hvu).2 (h u (G.anc_of_mem_E hvu))

theorem anc_leaf_eq {G : DAG V} {x u : V} (hx : x ∈ G.leaves) (hux : G.Anc u x) :
    u = x :=
  (G.isLeaf_iff_forall_anc_eq (G.leaves_subset_V hx)).mp hx u hux

/-! ### 3. Common Ancestors and Least Common Ancestors -/

/-- A vertex $v \in V(G)$ is a common ancestor of all elements in $p \subseteq V(G)$ if
$z \preceq_G v$ for all $z \in p$. -/
def IsSetCommonAnc (G : DAG V) (p : Finset V) (v : V) : Prop :=
  v ∈ G.V ∧ ∀ z ∈ p, G.Anc z v

/-- Definitional unfolding of `DAG.IsSetCommonAnc`. -/
lemma isSetCommonAnc_def (G : DAG V) (p : Finset V) (v : V) :
    G.IsSetCommonAnc p v = (v ∈ G.V ∧ ∀ z ∈ p, G.Anc z v) := rfl

/-- A vertex $v \in V(G)$ is a least ($\preceq_G$-minimal) common ancestor of $p$ if it is a
common ancestor of $p$ and no proper descendant of $v$ is a common ancestor of $p$. -/
def IsSetLCA (G : DAG V) (p : Finset V) (v : V) : Prop :=
  G.IsSetCommonAnc p v ∧ ∀ w, G.IsSetCommonAnc p w → G.Anc w v → w = v

/-- Definitional unfolding of `DAG.IsSetLCA`. -/
lemma isSetLCA_def (G : DAG V) (p : Finset V) (v : V) :
    G.IsSetLCA p v = (G.IsSetCommonAnc p v ∧ ∀ w, G.IsSetCommonAnc p w → G.Anc w v → w = v) := rfl

/-- A vertex $v \in V(G)$ is the unique least common ancestor $\mathrm{lca}_G(p)$ of $p$. -/
def IsSetUniqueLCA (G : DAG V) (p : Finset V) (v : V) : Prop :=
  G.IsSetLCA p v ∧ ∀ w, G.IsSetLCA p w → w = v

/-- Definitional unfolding of `DAG.IsSetUniqueLCA`. -/
lemma isSetUniqueLCA_def (G : DAG V) (p : Finset V) (v : V) :
    G.IsSetUniqueLCA p v = (G.IsSetLCA p v ∧ ∀ w, G.IsSetLCA p w → w = v) := rfl

/-- A vertex $v$ is a common ancestor of $x$ and $y$ if $x \preceq_G v$ and $y \preceq_G v$. -/
def IsCommonAnc (G : DAG V) (x y v : V) : Prop :=
  G.Anc x v ∧ G.Anc y v

/-- Definitional unfolding of `DAG.IsCommonAnc`. -/
lemma isCommonAnc_def (G : DAG V) (x y v : V) :
    G.IsCommonAnc x y v = (G.Anc x v ∧ G.Anc y v) := rfl

/-- A vertex $v$ is a least ($\preceq_G$-minimal) common ancestor of $x$ and $y$. -/
def IsLCA (G : DAG V) (x y v : V) : Prop :=
  G.IsCommonAnc x y v ∧ ∀ w, G.IsCommonAnc x y w → G.Anc w v → w = v

/-- Definitional unfolding of `DAG.IsLCA`. -/
lemma isLCA_def (G : DAG V) (x y v : V) :
    G.IsLCA x y v = (G.IsCommonAnc x y v ∧ ∀ w, G.IsCommonAnc x y w → G.Anc w v → w = v) := rfl

/-- A vertex $v$ is the unique least common ancestor $v = \mathrm{lca}_G(xy)$ of $x$ and $y$. -/
def IsUniqueLCA (G : DAG V) (x y v : V) : Prop :=
  G.IsLCA x y v ∧ ∀ w, G.IsLCA x y w → w = v

/-- Definitional unfolding of `DAG.IsUniqueLCA`. -/
lemma isUniqueLCA_def (G : DAG V) (x y v : V) :
    G.IsUniqueLCA x y v = (G.IsLCA x y v ∧ ∀ w, G.IsLCA x y w → w = v) := rfl

/-- The LCA $\mathrm{lca}_G(xy)$ is well-defined if $x$ and $y$ have a unique least common
ancestor in $G$. -/
def HasUniqueLCA (G : DAG V) (x y : V) : Prop :=
  ∃ v, G.IsUniqueLCA x y v

/-- Definitional unfolding of `DAG.HasUniqueLCA`. -/
lemma hasUniqueLCA_def (G : DAG V) (x y : V) :
    G.HasUniqueLCA x y = (∃ v, G.IsUniqueLCA x y v) := rfl

@[simp]
theorem isSetCommonAnc_pairSet_iff {G : DAG V} {x y v : V} :
    G.IsSetCommonAnc (pairSet x y) v ↔ G.IsCommonAnc x y v := by
  simp only [isSetCommonAnc_def, isCommonAnc_def, mem_pairSet, forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨_, hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.2.1, hx, hy⟩⟩

@[simp]
theorem isSetLCA_pairSet_iff {G : DAG V} {x y v : V} :
    G.IsSetLCA (pairSet x y) v ↔ G.IsLCA x y v := by
  simp [isSetLCA_def, isLCA_def]

@[simp]
theorem isSetUniqueLCA_pairSet_iff {G : DAG V} {x y v : V} :
    G.IsSetUniqueLCA (pairSet x y) v ↔ G.IsUniqueLCA x y v := by
  simp [isSetUniqueLCA_def, isUniqueLCA_def]

theorem isUniqueLCA_unique {G : DAG V} {x y u v : V}
    (hu : G.IsUniqueLCA x y u) (hv : G.IsUniqueLCA x y v) : u = v :=
  hv.2 u hu.1

theorem isSetUniqueLCA_unique {G : DAG V} {p : Finset V} {u v : V}
    (hu : G.IsSetUniqueLCA p u) (hv : G.IsSetUniqueLCA p v) : u = v :=
  hv.2 u hu.1

theorem isUniqueLCA_comm {G : DAG V} {x y v : V} :
    G.IsUniqueLCA x y v ↔ G.IsUniqueLCA y x v := by
  rw [← isSetUniqueLCA_pairSet_iff, pairSet_comm, isSetUniqueLCA_pairSet_iff]

/-! ### 4. Structural Classes of DAGs and Networks -/

/-- A DAG $G$ is phylogenetic if it contains no vertex $v$ with $\mathrm{outdeg}_G(v) = 1$ and
$\mathrm{indeg}_G(v) \le 1$. -/
def IsPhylogenetic (G : DAG V) : Prop :=
  ∀ v ∈ G.V, ¬ (G.outdeg v = 1 ∧ G.indeg v ≤ 1)

/-- Definitional unfolding of `DAG.IsPhylogenetic`. -/
lemma isPhylogenetic_def (G : DAG V) :
    G.IsPhylogenetic = (∀ v ∈ G.V, ¬ (G.outdeg v = 1 ∧ G.indeg v ≤ 1)) := rfl

/-- A DAG $G$ is strong-phylogenetic if it contains no vertex $v$ with
$\mathrm{outdeg}_G(v) = 1$. -/
def IsStrongPhylogenetic (G : DAG V) : Prop :=
  ∀ v ∈ G.V, G.outdeg v ≠ 1

/-- Definitional unfolding of `DAG.IsStrongPhylogenetic`. -/
lemma isStrongPhylogenetic_def (G : DAG V) :
    G.IsStrongPhylogenetic = (∀ v ∈ G.V, G.outdeg v ≠ 1) := rfl

theorem IsStrongPhylogenetic.isPhylogenetic {G : DAG V} (h : G.IsStrongPhylogenetic) :
    G.IsPhylogenetic :=
  fun v hv ⟨hout, _⟩ ↦ h v hv hout

/-- A DAG $G$ is separated if all hybrid vertices $v$ in $G$ have $\mathrm{outdeg}_G(v) = 1$. -/
def IsSeparated (G : DAG V) : Prop :=
  ∀ v ∈ G.V, G.IsHybrid v → G.outdeg v = 1

/-- Definitional unfolding of `DAG.IsSeparated`. -/
lemma isSeparated_def (G : DAG V) :
    G.IsSeparated = (∀ v ∈ G.V, G.IsHybrid v → G.outdeg v = 1) := rfl

/-- A DAG $G$ is binary if every tree vertex $v$ is either a leaf or has $\mathrm{outdeg}_G(v) = 2$,
and every hybrid vertex $v$ satisfies $\mathrm{indeg}_G(v) = 2$ and $\mathrm{outdeg}_G(v) = 1$. -/
def IsBinary (G : DAG V) : Prop :=
  (∀ v ∈ G.V, G.IsTreeVertex v → G.IsLeaf v ∨ G.outdeg v = 2) ∧
  (∀ v ∈ G.V, G.IsHybrid v → G.indeg v = 2 ∧ G.outdeg v = 1)

/-- Definitional unfolding of `DAG.IsBinary`. -/
lemma isBinary_def (G : DAG V) :
    G.IsBinary =
      ((∀ v ∈ G.V, G.IsTreeVertex v → G.IsLeaf v ∨ G.outdeg v = 2) ∧
       (∀ v ∈ G.V, G.IsHybrid v → G.indeg v = 2 ∧ G.outdeg v = 1)) := rfl

theorem IsBinary.isSeparated {G : DAG V} (h : G.IsBinary) : G.IsSeparated :=
  fun v hv hhyb ↦ (h.2 v hv hhyb).2

theorem IsBinary.isPhylogenetic {G : DAG V} (h : G.IsBinary) : G.IsPhylogenetic := by
  intro v hv ⟨hout, hin⟩
  rcases h.1 v hv ⟨hv, hin⟩ with ⟨_, hout0⟩ | hout2 <;> omega

/-- A DAG $G$ is 2-lca-relevant if every vertex $v \in V(G)$ is the unique LCA
$v = \mathrm{lca}_G(xy)$ for some leaves $x, y \in \mathrm{leaves}(G)$. -/
def IsTwoLCARelevant (G : DAG V) : Prop :=
  ∀ v ∈ G.V, ∃ x ∈ G.leaves, ∃ y ∈ G.leaves, G.IsUniqueLCA x y v

/-- Definitional unfolding of `DAG.IsTwoLCARelevant`. -/
lemma isTwoLCARelevant_def (G : DAG V) :
    G.IsTwoLCARelevant = (∀ v ∈ G.V, ∃ x ∈ G.leaves, ∃ y ∈ G.leaves, G.IsUniqueLCA x y v) := rfl

/-- A DAG $G$ has the 2-lca-property if $\mathrm{lca}_G(xy)$ is well-defined for all
$x, y \in \mathrm{leaves}(G)$. -/
def HasTwoLCAProperty (G : DAG V) : Prop :=
  ∀ x ∈ G.leaves, ∀ y ∈ G.leaves, G.HasUniqueLCA x y

/-- Definitional unfolding of `DAG.HasTwoLCAProperty`. -/
lemma hasTwoLCAProperty_def (G : DAG V) :
    G.HasTwoLCAProperty = (∀ x ∈ G.leaves, ∀ y ∈ G.leaves, G.HasUniqueLCA x y) := rfl

/-- An arc $(u, w) \in E(G)$ is a shortcut of $G$ if there is a directed $uw$-path in $G$ not
containing the arc $(u, w)$ (equivalently in a DAG, there exists $z \in V(G)$ with
$w \prec_G z \prec_G u$). -/
def IsShortcut (G : DAG V) (u w : V) : Prop :=
  (u, w) ∈ G.E ∧ ∃ z ∈ G.V, G.StrictAnc w z ∧ G.StrictAnc z u

/-- Definitional unfolding of `DAG.IsShortcut`. -/
lemma isShortcut_def (G : DAG V) (u w : V) :
    G.IsShortcut u w = ((u, w) ∈ G.E ∧ ∃ z ∈ G.V, G.StrictAnc w z ∧ G.StrictAnc z u) := rfl

/-- A DAG $G$ is shortcut-free if it contains no shortcuts. -/
def IsShortcutFree (G : DAG V) : Prop :=
  ∀ u w, ¬ G.IsShortcut u w

/-- Definitional unfolding of `DAG.IsShortcutFree`. -/
lemma isShortcutFree_def (G : DAG V) :
    G.IsShortcutFree = (∀ u w, ¬ G.IsShortcut u w) := rfl

/-- A DAG $G$ is tree-child if every non-leaf vertex $v \in V(G) \setminus \mathrm{leaves}(G)$ has
a child $u$ with $\mathrm{indeg}_G(u) = 1$. -/
def IsTreeChild (G : DAG V) : Prop :=
  ∀ v ∈ G.V, v ∉ G.leaves → ∃ u, (v, u) ∈ G.E ∧ G.indeg u = 1

/-- Definitional unfolding of `DAG.IsTreeChild`. -/
lemma isTreeChild_def (G : DAG V) :
    G.IsTreeChild = (∀ v ∈ G.V, v ∉ G.leaves → ∃ u, (v, u) ∈ G.E ∧ G.indeg u = 1) := rfl

/-- A DAG $G$ is normal if it is tree-child and shortcut-free. -/
def IsNormal (G : DAG V) : Prop :=
  G.IsTreeChild ∧ G.IsShortcutFree

/-- Definitional unfolding of `DAG.IsNormal`. -/
lemma isNormal_def (G : DAG V) : G.IsNormal = (G.IsTreeChild ∧ G.IsShortcutFree) := rfl

/-- A network is a DAG with a unique root. -/
def IsNetwork (G : DAG V) : Prop :=
  G.roots.card = 1

/-- Definitional unfolding of `DAG.IsNetwork`. -/
lemma isNetwork_def (G : DAG V) : G.IsNetwork = (G.roots.card = 1) := rfl

/-- A (rooted) tree is a network that does not contain hybrid vertices. -/
def IsTree (G : DAG V) : Prop :=
  G.IsNetwork ∧ ∀ v ∈ G.V, ¬ G.IsHybrid v

/-- Definitional unfolding of `DAG.IsTree`. -/
lemma isTree_def (G : DAG V) :
    G.IsTree = (G.IsNetwork ∧ ∀ v ∈ G.V, ¬ G.IsHybrid v) := rfl

/-- A vertex subset $B \subseteq V(G)$ is non-empty and weakly connected in the induced subgraph
$G[B]$. -/
def IsUndirectedConnected (G : DAG V) (B : Finset V) : Prop :=
  B ⊆ G.V ∧ B.Nonempty ∧
    ∀ u ∈ B, ∀ v ∈ B,
      ReflTransGen (fun a b ↦ a ∈ B ∧ b ∈ B ∧ ((a, b) ∈ G.E ∨ (b, a) ∈ G.E)) u v

/-- Definitional unfolding of `DAG.IsUndirectedConnected`. -/
lemma isUndirectedConnected_def (G : DAG V) (B : Finset V) :
    G.IsUndirectedConnected B =
      (B ⊆ G.V ∧ B.Nonempty ∧
        ∀ u ∈ B, ∀ v ∈ B,
          ReflTransGen (fun a b ↦ a ∈ B ∧ b ∈ B ∧ ((a, b) ∈ G.E ∨ (b, a) ∈ G.E)) u v) := rfl

/-- A vertex subset $B \subseteq V(G)$ induces a biconnected (non-separable) subgraph if $G[B]$ is
weakly connected and remains weakly connected after the removal of any single vertex $w \in B$
(whenever $B \setminus \{w\}$ is non-empty). -/
def IsBiconnectedSet [DecidableEq V] (G : DAG V) (B : Finset V) : Prop :=
  G.IsUndirectedConnected B ∧
    ∀ w ∈ B, (B.erase w).Nonempty → G.IsUndirectedConnected (B.erase w)

/-- Definitional unfolding of `DAG.IsBiconnectedSet`. -/
lemma isBiconnectedSet_def [DecidableEq V] (G : DAG V) (B : Finset V) :
    G.IsBiconnectedSet B =
      (G.IsUndirectedConnected B ∧
        ∀ w ∈ B, (B.erase w).Nonempty → G.IsUndirectedConnected (B.erase w)) := rfl

/-- A biconnected component of $G$ is an inclusion-maximal biconnected vertex subset
$B \subseteq V(G)$. -/
def IsBiconnectedComponent [DecidableEq V] (G : DAG V) (B : Finset V) : Prop :=
  G.IsBiconnectedSet B ∧ ∀ B', G.IsBiconnectedSet B' → B ⊆ B' → B' = B

/-- Definitional unfolding of `DAG.IsBiconnectedComponent`. -/
lemma isBiconnectedComponent_def [DecidableEq V] (G : DAG V) (B : Finset V) :
    G.IsBiconnectedComponent B =
      (G.IsBiconnectedSet B ∧ ∀ B', G.IsBiconnectedSet B' → B ⊆ B' → B' = B) := rfl

/-- A vertex $r \in B$ is $\preceq_G$-maximal in $B$ if no $u \in B$ satisfies $r \prec_G u$. -/
def IsMaximalIn (G : DAG V) (B : Finset V) (r : V) : Prop :=
  r ∈ B ∧ ∀ u ∈ B, G.Anc r u → u = r

/-- Definitional unfolding of `DAG.IsMaximalIn`. -/
lemma isMaximalIn_def (G : DAG V) (B : Finset V) (r : V) :
    G.IsMaximalIn B r = (r ∈ B ∧ ∀ u ∈ B, G.Anc r u → u = r) := rfl

/-- A network $N$ is level-1 if each inclusion-maximal biconnected subgraph $B$ of $N$ has a
$\preceq_N$-maximal vertex $r \in B$ and contains at most one hybrid vertex in $B \setminus
\{r\}$. -/
def IsLevelOne [DecidableEq V] (G : DAG V) : Prop :=
  G.IsNetwork ∧
    ∀ B, G.IsBiconnectedComponent B →
      ∀ r, G.IsMaximalIn B r →
        ∀ h₁ ∈ B.erase r, ∀ h₂ ∈ B.erase r, G.IsHybrid h₁ → G.IsHybrid h₂ → h₁ = h₂

/-- Definitional unfolding of `DAG.IsLevelOne`. -/
lemma isLevelOne_def [DecidableEq V] (G : DAG V) :
    G.IsLevelOne =
      (G.IsNetwork ∧
        ∀ B, G.IsBiconnectedComponent B →
          ∀ r, G.IsMaximalIn B r →
            ∀ h₁ ∈ B.erase r, ∀ h₂ ∈ B.erase r, G.IsHybrid h₁ → G.IsHybrid h₂ → h₁ = h₂) := rfl

end Basic
end DAG
end Papers.arxiv_2606_16963

