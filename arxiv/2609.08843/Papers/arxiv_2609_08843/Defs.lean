module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Computability.NFA

/-!
# Decorated Graphs, Covering Maps, and Graph-Based Automata

This module defines oriented edge-colored (*decorated*) graphs, graph homomorphisms and
isomorphisms, graph operations (disjoint union, tensor product, relabeling, induced subgraphs,
and vertex quotients), covering maps, directed edge-color step alphabets, word inversion, and
the graph-based nondeterministic finite automaton `A(G)` and language `L(G)`.

## Main declarations

- `Papers.arxiv_2609_08843.DecoratedGraph`: oriented `C`-edge-colored graph relation on `V`.
- `Papers.arxiv_2609_08843.DecoratedGraph.Hom` (`G →dg H`) and
  `Papers.arxiv_2609_08843.DecoratedGraph.Iso` (`G ≃dg H`): color- and orientation-preserving
  graph homomorphisms and isomorphisms.
- `Papers.arxiv_2609_08843.DecoratedGraph.disjointUnion` (`G ⊔dg H`),
  `Papers.arxiv_2609_08843.DecoratedGraph.tensorProd` (`G ×dg H`),
  `Papers.arxiv_2609_08843.DecoratedGraph.relabel`,
  `Papers.arxiv_2609_08843.DecoratedGraph.induce`,
  `Papers.arxiv_2609_08843.DecoratedGraph.quotient`: operations on decorated graphs.
- `Papers.arxiv_2609_08843.DecoratedGraph.Hom.IsCoveringMap` and
  `Papers.arxiv_2609_08843.DecoratedGraph.IsCover`: surjective local isomorphisms of decorated
  graphs.
- `Papers.arxiv_2609_08843.DirArrow`, `Papers.arxiv_2609_08843.wordInv`: forward/backward
  colored step alphabet and word inversion.
- `Papers.arxiv_2609_08843.DecoratedGraph.toNFA` and
  `Papers.arxiv_2609_08843.DecoratedGraph.language`: the NFA `A(G)` with every vertex initial
  and accepting, and its recognized language `L(G)`.

## Source correspondence

Corresponds to `graph_automata.tex` (`arXiv:2609.08843v1`),
Section 2.1 and Definition 3 (`def:double-cover`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08843

/-! ### Decorated Graphs and Morphisms -/

/-- A decorated graph with vertex type `V` and edge-color type `C`, where `adj u v c` means there
is a directed arc from `u` to `v` of color `c`. Undirected edge-colored graphs are represented by
symmetric decorated graphs (`adj u v c ↔ adj v u c`), and uncolored oriented graphs by `C = Unit`.
-/
@[ext]
structure DecoratedGraph (V : Type*) (C : Type*) where
  /-- Adjacency relation `u →_c v` between vertices `u` and `v` with color `c`. -/
  adj : V → V → C → Prop

namespace DecoratedGraph

variable {V V₁ V₂ V₃ C C₁ C₂ : Type*}

/-- A decorated graph is *symmetric* (undirected) if every arc `u →_c v` has a matching opposite
arc `v →_c u`. -/
def IsSymmetric (G : DecoratedGraph V C) : Prop :=
  ∀ u v c, G.adj u v c ↔ G.adj v u c

theorem isSymmetric_def (G : DecoratedGraph V C) :
    G.IsSymmetric ↔ ∀ u v c, G.adj u v c ↔ G.adj v u c := Iff.rfl

@[simp]
theorem isSymmetric_iff (G : DecoratedGraph V C) :
    G.IsSymmetric ↔ ∀ u v c, G.adj u v c ↔ G.adj v u c := Iff.rfl

theorem IsSymmetric.symm {G : DecoratedGraph V C} (h : G.IsSymmetric) {u v : V} {c : C} :
    G.adj u v c → G.adj v u c := (h u v c).mp

/-- A homomorphism of decorated graphs `G →dg H`, preserving edge colors and arc orientations. -/
@[ext]
structure Hom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) where
  /-- Underlying vertex map. -/
  toFun : V₁ → V₂
  /-- Preservation of colored directed arcs. -/
  map_adj' : ∀ {u v c}, G.adj u v c → H.adj (toFun u) (toFun v) c

/-- Scoped infix notation `G →dg H` for decorated graph homomorphisms. -/
scoped[Papers.arxiv_2609_08843] infixr:25 " →dg " => DecoratedGraph.Hom

instance instFunLikeHom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    FunLike (G →dg H) V₁ V₂ where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

theorem Hom.map_adj {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (f : G →dg H)
    {u v : V₁} {c : C} (h : G.adj u v c) : H.adj (f u) (f v) c :=
  f.map_adj' h

@[simp]
theorem Hom.coe_mk {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (f : V₁ → V₂) (hf : ∀ {u v c}, G.adj u v c → H.adj (f u) (f v) c) :
    ((⟨f, hf⟩ : G →dg H) : V₁ → V₂) = f := rfl

/-- The identity homomorphism on a decorated graph. -/
def Hom.id (G : DecoratedGraph V C) : G →dg G where
  toFun v := v
  map_adj' h := h

@[simp]
theorem Hom.id_apply (G : DecoratedGraph V C) (v : V) : Hom.id G v = v := rfl

/-- Composition of decorated graph homomorphisms. -/
def Hom.comp {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} {K : DecoratedGraph V₃ C}
    (g : H →dg K) (f : G →dg H) : G →dg K where
  toFun v := g (f v)
  map_adj' h := g.map_adj (f.map_adj h)

@[simp]
theorem Hom.comp_apply {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {K : DecoratedGraph V₃ C} (g : H →dg K) (f : G →dg H) (v : V₁) :
    g.comp f v = g (f v) := rfl

/-- An isomorphism of decorated graphs `G ≃dg H`. -/
@[ext]
structure Iso (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) where
  /-- Underlying vertex equivalence. -/
  toEquiv : V₁ ≃ V₂
  /-- Equivalence of colored directed arcs. -/
  map_adj_iff' : ∀ {u v c}, H.adj (toEquiv u) (toEquiv v) c ↔ G.adj u v c

/-- Scoped infix notation `G ≃dg H` for decorated graph isomorphisms. -/
scoped[Papers.arxiv_2609_08843] infixl:25 " ≃dg " => DecoratedGraph.Iso

instance instEquivLikeIso (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    EquivLike (G ≃dg H) V₁ V₂ where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

theorem Iso.map_adj_iff {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H)
    {u v : V₁} {c : C} : H.adj (e u) (e v) c ↔ G.adj u v c :=
  e.map_adj_iff'

/-- View a decorated graph isomorphism as a homomorphism. -/
def Iso.toHom {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H) : G →dg H where
  toFun := e
  map_adj' h := e.map_adj_iff.mpr h

@[simp]
theorem Iso.toHom_apply {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H)
    (v : V₁) : e.toHom v = e v := rfl

/-- The identity isomorphism on a decorated graph. -/
def Iso.refl (G : DecoratedGraph V C) : G ≃dg G where
  toEquiv := Equiv.refl V
  map_adj_iff' := Iff.rfl

@[simp]
theorem Iso.refl_apply (G : DecoratedGraph V C) (v : V) : Iso.refl G v = v := rfl

/-- Inverse of a decorated graph isomorphism. -/
def Iso.symm {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H) : H ≃dg G where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {u v c} := by
    have h := e.map_adj_iff (u := e.toEquiv.symm u) (v := e.toEquiv.symm v) (c := c)
    have hu : e (e.toEquiv.symm u) = u := e.toEquiv.apply_symm_apply u
    have hv : e (e.toEquiv.symm v) = v := e.toEquiv.apply_symm_apply v
    rw [hu, hv] at h
    exact h.symm

@[simp]
theorem Iso.symm_apply_apply {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H)
    (v : V₁) : e.symm (e v) = v := e.toEquiv.symm_apply_apply v

@[simp]
theorem Iso.apply_symm_apply {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H)
    (w : V₂) : e (e.symm w) = w := e.toEquiv.apply_symm_apply w

/-- Composition of decorated graph isomorphisms. -/
def Iso.trans {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} {K : DecoratedGraph V₃ C}
    (e₁ : G ≃dg H) (e₂ : H ≃dg K) : G ≃dg K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff' := by
    intro u v c
    exact (e₂.map_adj_iff (u := e₁ u) (v := e₁ v) (c := c)).trans e₁.map_adj_iff

@[simp]
theorem Iso.trans_apply {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {K : DecoratedGraph V₃ C} (e₁ : G ≃dg H) (e₂ : H ≃dg K) (v : V₁) :
    e₁.trans e₂ v = e₂ (e₁ v) := rfl

/-! ### Graph Operations -/

/-- Disjoint union `G ⊔dg H` of two decorated graphs. -/
def disjointUnion (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    DecoratedGraph (V₁ ⊕ V₂) C where
  adj
    | .inl u, .inl v, c => G.adj u v c
    | .inr u, .inr v, c => H.adj u v c
    | _, _, _ => False

/-- Scoped infix notation `G ⊔dg H` for the disjoint union of decorated graphs. -/
scoped[Papers.arxiv_2609_08843] infixl:65 " ⊔dg " => DecoratedGraph.disjointUnion

theorem disjointUnion_def (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (x y : V₁ ⊕ V₂) (c : C) :
    (G ⊔dg H).adj x y c ↔ match x, y with
      | .inl u, .inl v => G.adj u v c
      | .inr u, .inr v => H.adj u v c
      | _, _ => False := by
  cases x <;> cases y <;> rfl

@[simp]
theorem disjointUnion_adj_inl_inl (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (u v : V₁) (c : C) : (G ⊔dg H).adj (.inl u) (.inl v) c ↔ G.adj u v c := Iff.rfl

@[simp]
theorem disjointUnion_adj_inr_inr (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (u v : V₂) (c : C) : (G ⊔dg H).adj (.inr u) (.inr v) c ↔ H.adj u v c := Iff.rfl

@[simp]
theorem disjointUnion_adj_inl_inr (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (u : V₁) (v : V₂) (c : C) : ¬(G ⊔dg H).adj (.inl u) (.inr v) c := False.elim

@[simp]
theorem disjointUnion_adj_inr_inl (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (u : V₂) (v : V₁) (c : C) : ¬(G ⊔dg H).adj (.inr u) (.inl v) c := False.elim

/-- Left inclusion into a disjoint union of decorated graphs. -/
def inlHom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) : G →dg (G ⊔dg H) where
  toFun := Sum.inl
  map_adj' h := h

@[simp]
theorem inlHom_apply (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) (v : V₁) :
    inlHom G H v = .inl v := rfl

/-- Right inclusion into a disjoint union of decorated graphs. -/
def inrHom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) : H →dg (G ⊔dg H) where
  toFun := Sum.inr
  map_adj' h := h

@[simp]
theorem inrHom_apply (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) (v : V₂) :
    inrHom G H v = .inr v := rfl

/-- Tensor (categorical) product `G ×dg H` of two decorated graphs. -/
def tensorProd (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    DecoratedGraph (V₁ × V₂) C where
  adj x y c := G.adj x.1 y.1 c ∧ H.adj x.2 y.2 c

/-- Scoped infix notation `G ×dg H` for the tensor product of decorated graphs. -/
scoped[Papers.arxiv_2609_08843] infixl:70 " ×dg " => DecoratedGraph.tensorProd

theorem tensorProd_def (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (x y : V₁ × V₂) (c : C) :
    (G ×dg H).adj x y c ↔ G.adj x.1 y.1 c ∧ H.adj x.2 y.2 c := Iff.rfl

@[simp]
theorem tensorProd_adj (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C)
    (x y : V₁ × V₂) (c : C) :
    (G ×dg H).adj x y c ↔ G.adj x.1 y.1 c ∧ H.adj x.2 y.2 c := Iff.rfl

/-- First projection from a tensor product of decorated graphs. -/
def fstHom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) : (G ×dg H) →dg G where
  toFun := Prod.fst
  map_adj' h := h.1

@[simp]
theorem fstHom_apply (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) (x : V₁ × V₂) :
    fstHom G H x = x.1 := rfl

/-- Second projection from a tensor product of decorated graphs. -/
def sndHom (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) : (G ×dg H) →dg H where
  toFun := Prod.snd
  map_adj' h := h.2

@[simp]
theorem sndHom_apply (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) (x : V₁ × V₂) :
    sndHom G H x = x.2 := rfl

/-- Universal pairing homomorphism into a tensor product of decorated graphs. -/
def prodHom {P : DecoratedGraph V C} {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (f : P →dg G) (g : P →dg H) : P →dg (G ×dg H) where
  toFun v := (f v, g v)
  map_adj' h := ⟨f.map_adj h, g.map_adj h⟩

@[simp]
theorem prodHom_apply {P : DecoratedGraph V C} {G : DecoratedGraph V₁ C}
    {H : DecoratedGraph V₂ C} (f : P →dg G) (g : P →dg H) (v : V) :
    prodHom f g v = (f v, g v) := rfl

/-- Relabel the edge colors of a decorated graph along `f : C₁ → C₂`. -/
def relabel (f : C₁ → C₂) (G : DecoratedGraph V C₁) : DecoratedGraph V C₂ where
  adj u v c₂ := ∃ c₁, f c₁ = c₂ ∧ G.adj u v c₁

theorem relabel_def (f : C₁ → C₂) (G : DecoratedGraph V C₁) (u v : V) (c₂ : C₂) :
    (G.relabel f).adj u v c₂ ↔ ∃ c₁, f c₁ = c₂ ∧ G.adj u v c₁ := Iff.rfl

@[simp]
theorem relabel_adj (f : C₁ → C₂) (G : DecoratedGraph V C₁) (u v : V) (c₂ : C₂) :
    (G.relabel f).adj u v c₂ ↔ ∃ c₁, f c₁ = c₂ ∧ G.adj u v c₁ := Iff.rfl

/-- Induced subgraph of a decorated graph on a subset `S : Set V`. -/
def induce (G : DecoratedGraph V C) (S : Set V) : DecoratedGraph S C where
  adj u v c := G.adj u.1 v.1 c

theorem induce_def (G : DecoratedGraph V C) (S : Set V) (u v : S) (c : C) :
    (G.induce S).adj u v c ↔ G.adj u.1 v.1 c := Iff.rfl

@[simp]
theorem induce_adj (G : DecoratedGraph V C) (S : Set V) (u v : S) (c : C) :
    (G.induce S).adj u v c ↔ G.adj u.1 v.1 c := Iff.rfl

/-- Inclusion homomorphism from an induced subgraph. -/
def induceHom (G : DecoratedGraph V C) (S : Set V) : G.induce S →dg G where
  toFun := Subtype.val
  map_adj' h := h

@[simp]
theorem induceHom_apply (G : DecoratedGraph V C) (S : Set V) (u : S) :
    G.induceHom S u = u.1 := rfl

/-- Quotient of a decorated graph by a vertex relation `r : V → V → Prop`. -/
def quotient (G : DecoratedGraph V C) (r : V → V → Prop) : DecoratedGraph (Quot r) C where
  adj x y c := ∃ u v, Quot.mk r u = x ∧ Quot.mk r v = y ∧ G.adj u v c

theorem quotient_def (G : DecoratedGraph V C) (r : V → V → Prop) (x y : Quot r) (c : C) :
    (G.quotient r).adj x y c ↔ ∃ u v, Quot.mk r u = x ∧ Quot.mk r v = y ∧ G.adj u v c := Iff.rfl

@[simp]
theorem quotient_adj_mk (G : DecoratedGraph V C) (r : V → V → Prop) (u v : V) (c : C) :
    (G.quotient r).adj (Quot.mk r u) (Quot.mk r v) c ↔
      ∃ u' v', Quot.mk r u' = Quot.mk r u ∧ Quot.mk r v' = Quot.mk r v ∧ G.adj u' v' c := Iff.rfl

/-- Quotient homomorphism from `G` to `G.quotient r`. -/
def quotientHom (G : DecoratedGraph V C) (r : V → V → Prop) : G →dg G.quotient r where
  toFun := Quot.mk r
  map_adj' h := ⟨_, _, rfl, rfl, h⟩

@[simp]
theorem quotientHom_apply (G : DecoratedGraph V C) (r : V → V → Prop) (v : V) :
    G.quotientHom r v = Quot.mk r v := rfl

/-- Underlying undirected simple graph of a decorated graph (ignoring colors, orientations,
multiplicities, and self-loops). -/
def toSimpleGraph (G : DecoratedGraph V C) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ c, G.adj u v c ∨ G.adj v u c
  symm.symm _ _ := by
    rintro ⟨hne, c, h | h⟩
    · exact ⟨hne.symm, c, Or.inr h⟩
    · exact ⟨hne.symm, c, Or.inl h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem toSimpleGraph_def (G : DecoratedGraph V C) (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ c, G.adj u v c ∨ G.adj v u c := Iff.rfl

@[simp]
theorem toSimpleGraph_adj (G : DecoratedGraph V C) (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ c, G.adj u v c ∨ G.adj v u c := Iff.rfl

/-- A decorated graph is *connected* if its underlying simple graph is connected. -/
def IsConnected (G : DecoratedGraph V C) : Prop :=
  G.toSimpleGraph.Connected

theorem isConnected_def (G : DecoratedGraph V C) :
    G.IsConnected ↔ G.toSimpleGraph.Connected := Iff.rfl

@[simp]
theorem isConnected_iff (G : DecoratedGraph V C) :
    G.IsConnected ↔ G.toSimpleGraph.Connected := Iff.rfl

/-! ### Covering Maps -/

/-- A homomorphism `f : G →dg H` is a *covering map* (`def:double-cover`) if `f` is surjective on
vertices and maps the out-neighborhood and in-neighborhood of every vertex `v` in each color `c`
bijectively onto those of `f v`. -/
def Hom.IsCoveringMap {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (f : G →dg H) : Prop :=
  Function.Surjective f ∧
    (∀ v c, Function.Bijective
      (fun w : {w : V₁ // G.adj v w c} ↦
        (⟨f w.1, f.map_adj w.2⟩ : {w' : V₂ // H.adj (f v) w' c}))) ∧
    (∀ v c, Function.Bijective
      (fun w : {w : V₁ // G.adj w v c} ↦
        (⟨f w.1, f.map_adj w.2⟩ : {w' : V₂ // H.adj w' (f v) c})))

theorem Hom.isCoveringMap_def {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    (f : G →dg H) :
    f.IsCoveringMap ↔
      Function.Surjective f ∧
      (∀ v c, Function.Bijective
        (fun w : {w : V₁ // G.adj v w c} ↦
          (⟨f w.1, f.map_adj w.2⟩ : {w' : V₂ // H.adj (f v) w' c}))) ∧
      (∀ v c, Function.Bijective
        (fun w : {w : V₁ // G.adj w v c} ↦
          (⟨f w.1, f.map_adj w.2⟩ : {w' : V₂ // H.adj w' (f v) c}))) := Iff.rfl

theorem Hom.IsCoveringMap.surjective {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) : Function.Surjective f := hf.1

theorem Hom.IsCoveringMap.existsUnique_out {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) (v : V₁) {w' : V₂} {c : C}
    (h : H.adj (f v) w' c) : ∃! w : V₁, G.adj v w c ∧ f w = w' := by
  obtain ⟨⟨w, hvw⟩, hw⟩ := (hf.2.1 v c).2 ⟨w', h⟩
  refine ⟨w, ⟨hvw, Subtype.ext_iff.mp hw⟩, fun u ⟨hvu, hu⟩ ↦ ?_⟩
  have hinj : (⟨f u, f.map_adj hvu⟩ : {x // H.adj (f v) x c}) = ⟨f w, f.map_adj hvw⟩ :=
    Subtype.ext (hu.trans (Subtype.ext_iff.mp hw).symm)
  exact Subtype.ext_iff.mp ((hf.2.1 v c).1 (a₁ := ⟨u, hvu⟩) (a₂ := ⟨w, hvw⟩) hinj)

theorem Hom.IsCoveringMap.existsUnique_in {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C}
    {f : G →dg H} (hf : f.IsCoveringMap) (v : V₁) {w' : V₂} {c : C}
    (h : H.adj w' (f v) c) : ∃! w : V₁, G.adj w v c ∧ f w = w' := by
  obtain ⟨⟨w, hwv⟩, hw⟩ := (hf.2.2 v c).2 ⟨w', h⟩
  refine ⟨w, ⟨hwv, Subtype.ext_iff.mp hw⟩, fun u ⟨huv, hu⟩ ↦ ?_⟩
  have hinj : (⟨f u, f.map_adj huv⟩ : {x // H.adj x (f v) c}) = ⟨f w, f.map_adj hwv⟩ :=
    Subtype.ext (hu.trans (Subtype.ext_iff.mp hw).symm)
  exact Subtype.ext_iff.mp ((hf.2.2 v c).1 (a₁ := ⟨u, huv⟩) (a₂ := ⟨w, hwv⟩) hinj)

/-- `G` is a *cover* of `H` (`def:double-cover`) if there exists a covering map `G →dg H`. -/
def IsCover (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) : Prop :=
  ∃ f : G →dg H, f.IsCoveringMap

theorem isCover_def (G : DecoratedGraph V₁ C) (H : DecoratedGraph V₂ C) :
    G.IsCover H ↔ ∃ f : G →dg H, f.IsCoveringMap := Iff.rfl

end DecoratedGraph

/-! ### Directed Arrows, Word Inversion, and Graph-Based NFA -/

/-- Alphabet of directed colored steps over color set `C`: forward (`fwd c`) or backward (`bwd c`).
-/
inductive DirArrow (C : Type*) : Type _
  | fwd (c : C) : DirArrow C
  | bwd (c : C) : DirArrow C
  deriving DecidableEq, Repr

namespace DirArrow

variable {C : Type*}

/-- Opposite-direction arrow (`fwd c ↔ bwd c`). -/
def inv : DirArrow C → DirArrow C
  | fwd c => bwd c
  | bwd c => fwd c

theorem inv_def (a : DirArrow C) :
    a.inv = match a with | fwd c => bwd c | bwd c => fwd c := rfl

@[simp]
theorem inv_fwd (c : C) : (fwd c : DirArrow C).inv = bwd c := rfl

@[simp]
theorem inv_bwd (c : C) : (bwd c : DirArrow C).inv = fwd c := rfl

@[simp]
theorem inv_inv (a : DirArrow C) : a.inv.inv = a := by
  cases a <;> rfl

theorem inv_injective : Function.Injective (inv : DirArrow C → DirArrow C) :=
  fun a b h ↦ by rw [← inv_inv a, ← inv_inv b, h]

end DirArrow

/-- Reverse-complement (orientation-reversing) inverse of a word over `DirArrow C` (Definition 1).
-/
def wordInv {C : Type*} : List (DirArrow C) → List (DirArrow C)
  | [] => []
  | a :: w => wordInv w ++ [a.inv]

@[simp]
theorem wordInv_nil {C : Type*} : wordInv ([] : List (DirArrow C)) = [] := rfl

@[simp]
theorem wordInv_singleton {C : Type*} (a : DirArrow C) : wordInv [a] = [a.inv] := rfl

@[simp]
theorem wordInv_cons {C : Type*} (a : DirArrow C) (w : List (DirArrow C)) :
    wordInv (a :: w) = wordInv w ++ [a.inv] := rfl

@[simp]
theorem wordInv_append {C : Type*} (w₁ w₂ : List (DirArrow C)) :
    wordInv (w₁ ++ w₂) = wordInv w₂ ++ wordInv w₁ := by
  induction w₁ with
  | nil => simp
  | cons a w₁ ih => simp [ih, List.append_assoc]

@[simp]
theorem wordInv_wordInv {C : Type*} (w : List (DirArrow C)) : wordInv (wordInv w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

@[simp]
theorem length_wordInv {C : Type*} (w : List (DirArrow C)) : (wordInv w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem wordInv_injective {C : Type*} : Function.Injective (wordInv : List (DirArrow C) → _) :=
  fun w₁ w₂ h ↦ by rw [← wordInv_wordInv w₁, ← wordInv_wordInv w₂, h]

namespace DecoratedGraph

variable {V V₁ V₂ C : Type*}

/-- The graph-based NFA `A(G)` associated with a decorated graph `G`: every vertex is both initial
and accepting, `fwd c` follows `G.adj u v c`, and `bwd c` follows `G.adj v u c`. -/
def toNFA (G : DecoratedGraph V C) : NFA (DirArrow C) V where
  step u
    | .fwd c => {v | G.adj u v c}
    | .bwd c => {v | G.adj v u c}
  start := Set.univ
  accept := Set.univ

theorem toNFA_def (G : DecoratedGraph V C) :
    G.toNFA = {
      step := fun u a ↦ match a with
        | .fwd c => {v | G.adj u v c}
        | .bwd c => {v | G.adj v u c}
      start := Set.univ
      accept := Set.univ } := rfl

@[simp]
theorem toNFA_start (G : DecoratedGraph V C) : G.toNFA.start = Set.univ := rfl

@[simp]
theorem toNFA_accept (G : DecoratedGraph V C) : G.toNFA.accept = Set.univ := rfl

@[simp]
theorem mem_toNFA_step_fwd (G : DecoratedGraph V C) (u v : V) (c : C) :
    v ∈ G.toNFA.step u (.fwd c) ↔ G.adj u v c := Iff.rfl

@[simp]
theorem mem_toNFA_step_bwd (G : DecoratedGraph V C) (u v : V) (c : C) :
    v ∈ G.toNFA.step u (.bwd c) ↔ G.adj v u c := Iff.rfl

theorem mem_toNFA_step_inv (G : DecoratedGraph V C) (u v : V) (a : DirArrow C) :
    u ∈ G.toNFA.step v a.inv ↔ v ∈ G.toNFA.step u a := by
  cases a <;> simp

/-- The word language `L(G)` accepted by the graph-based automaton `G.toNFA`. -/
def language (G : DecoratedGraph V C) : Language (DirArrow C) :=
  G.toNFA.accepts

theorem language_def (G : DecoratedGraph V C) : G.language = G.toNFA.accepts := rfl

theorem mem_language_iff (G : DecoratedGraph V C) {w : List (DirArrow C)} :
    w ∈ G.language ↔ ∃ u v : V, v ∈ G.toNFA.evalFrom {u} w := by
  rw [language_def, NFA.mem_accepts, toNFA_start, toNFA_accept, NFA.evalFrom_eq_biUnion_singleton]
  simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, true_and]
  exact exists_comm

@[simp]
theorem nil_mem_language_iff (G : DecoratedGraph V C) :
    ([] : List (DirArrow C)) ∈ G.language ↔ Nonempty V := by
  rw [mem_language_iff]
  simp only [NFA.evalFrom_nil, Set.mem_singleton_iff]
  exact ⟨fun ⟨u, _, _⟩ ↦ ⟨u⟩, fun ⟨u⟩ ↦ ⟨u, u, rfl⟩⟩

theorem mem_evalFrom_singleton_cons (G : DecoratedGraph V C) (u v : V) (a : DirArrow C)
    (w : List (DirArrow C)) :
    v ∈ G.toNFA.evalFrom {u} (a :: w) ↔
      ∃ x : V, x ∈ G.toNFA.step u a ∧ v ∈ G.toNFA.evalFrom {x} w := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]

theorem mem_evalFrom_singleton_append (G : DecoratedGraph V C) (u v : V)
    (w₁ w₂ : List (DirArrow C)) :
    v ∈ G.toNFA.evalFrom {u} (w₁ ++ w₂) ↔
      ∃ x : V, x ∈ G.toNFA.evalFrom {u} w₁ ∧ v ∈ G.toNFA.evalFrom {x} w₂ := by
  rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]

theorem mem_evalFrom_singleton_wordInv_iff (G : DecoratedGraph V C) (u v : V)
    (w : List (DirArrow C)) :
    u ∈ G.toNFA.evalFrom {v} (wordInv w) ↔ v ∈ G.toNFA.evalFrom {u} w := by
  induction w generalizing u v with
  | nil => simp [eq_comm]
  | cons a w ih =>
    rw [wordInv_cons, mem_evalFrom_singleton_append, mem_evalFrom_singleton_cons]
    constructor
    · rintro ⟨x, hx, hv⟩
      rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, mem_toNFA_step_inv] at hv
      exact ⟨x, hv, (ih x v).mp hx⟩
    · rintro ⟨x, hx, hv⟩
      refine ⟨x, (ih x v).mpr hv, ?_⟩
      rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, mem_toNFA_step_inv]
      exact hx

/-- A homomorphism `f : G →dg H` maps every valid walk in `G` to a valid walk in `H`. -/
theorem Hom.evalFrom_subset {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (f : G →dg H)
    {u v : V₁} {w : List (DirArrow C)} (h : v ∈ G.toNFA.evalFrom {u} w) :
    f v ∈ H.toNFA.evalFrom {f u} w := by
  induction w generalizing u with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h ⊢
    rw [h]
  | cons a w ih =>
    obtain ⟨x, hx, hv⟩ := (G.mem_evalFrom_singleton_cons u v a w).mp h
    refine (H.mem_evalFrom_singleton_cons (f u) (f v) a w).mpr ⟨f x, ?_, ih hv⟩
    cases a with
    | fwd c => exact f.map_adj hx
    | bwd c => exact f.map_adj hx

/-- A homomorphism `f : G →dg H` induces a language inclusion `G.language ≤ H.language`. -/
theorem Hom.language_subset {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (f : G →dg H) :
    G.language ≤ H.language := by
  intro w hw
  obtain ⟨u, v, huv⟩ := G.mem_language_iff.mp hw
  exact H.mem_language_iff.mpr ⟨f u, f v, f.evalFrom_subset huv⟩

/-- Isomorphic decorated graphs recognize the same word language. -/
theorem Iso.language_eq {G : DecoratedGraph V₁ C} {H : DecoratedGraph V₂ C} (e : G ≃dg H) :
    G.language = H.language :=
  le_antisymm e.toHom.language_subset e.symm.toHom.language_subset

end DecoratedGraph

end Papers.arxiv_2609_08843
