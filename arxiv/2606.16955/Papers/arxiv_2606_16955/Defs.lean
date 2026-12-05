module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Data.ENat.Lattice

/-!
# Core Definitions for Clean Canonical Ramsey Systems

Foundational definitions and graph-invariant helpers for the formalization of
Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht, *Canonical Ramsey theorem for graphs with clean
intersections* (`arXiv:2606.16955`):

* `OrderedIndCopy`: order-preserving induced copies of ordered simple graphs, extending
  `SimpleGraph.Embedding` (`F ↪g H`) and bridging to `SimpleGraph.OrderedCopy`.
* `edgeMin`, `edgeMax`, `IsMonochromatic`, `IsMinColored`, `IsMaxColored`, `IsRainbow`,
  `IsCanonical`, `IsNonStrictMinColored`, `IsNonStrictMaxColored`: Erdős–Rado canonical edge
  colorings and their non-strict cherry relaxations.
* `HasCleanIntersection`, `OrderedFSystem`, `IsHomogeneous`, `IsDistancePreserving`,
  `IsNInduced`, `IsConform`: clean intersections, homogeneous colorings, distance preservation,
  `n`-inducedness, and `n`-conformity (`def:conf`).
* `OrderedConglomerate`, `IsCleanConglomerate`, `MonoArrow`, `CanRamsey`: conglomerates,
  clean conglomerates (`dfn:54`), and partition arrows.
* Graph-invariant helpers (`cliqueNum_eq_of_copy_of_hom`, `eoddGirth_eq_of_copy_of_hom`) and
  `main_implies_simple` (`thm:main` → `thm:main-simple`).
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Ordered Induced Copies -/

section OrderedIndCopy

section Basic

variable {W V : Type*} [Preorder W] [Preorder V] {F : SimpleGraph W} {G : SimpleGraph V}

/-- An order-preserving induced copy of an ordered simple graph `F` in an ordered simple graph
`G`: a graph embedding `F ↪g G` whose vertex map is strictly monotone. -/
structure OrderedIndCopy (F : SimpleGraph W) (G : SimpleGraph V) where
  /-- The underlying graph embedding `F ↪g G`. -/
  toGraphEmbedding : F ↪g G
  /-- The underlying vertex map strictly preserves the vertex order. -/
  strictMono' : StrictMono toGraphEmbedding

namespace OrderedIndCopy

instance : FunLike (OrderedIndCopy F G) W V where
  coe f := DFunLike.coe f.toGraphEmbedding
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Two ordered induced copies are equal iff they agree on every vertex. -/
@[ext]
theorem ext {f g : OrderedIndCopy F G} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toGraphEmbedding (f : OrderedIndCopy F G) : ⇑f.toGraphEmbedding = f := rfl

@[simp]
theorem toGraphEmbedding_apply (f : OrderedIndCopy F G) (a : W) :
    f.toGraphEmbedding a = f a := rfl

@[simp]
theorem coe_mk (f : F ↪g G) (hf : StrictMono f) : ⇑(OrderedIndCopy.mk f hf) = f := rfl

/-- The underlying vertex map is strictly monotone. -/
theorem strictMono (f : OrderedIndCopy F G) : StrictMono f := f.strictMono'

/-- The underlying vertex map is injective. -/
theorem injective (f : OrderedIndCopy F G) : Function.Injective f := f.toGraphEmbedding.injective

/-- An ordered induced copy preserves and reflects adjacency. -/
@[simp]
theorem map_adj_iff (f : OrderedIndCopy F G) {u v : W} : G.Adj (f u) (f v) ↔ F.Adj u v :=
  f.toGraphEmbedding.map_adj_iff

/-- Convert an `OrderedIndCopy` to `SimpleGraph.OrderedCopy`. -/
def toOrderedCopy (f : OrderedIndCopy F G) : SimpleGraph.OrderedCopy F G where
  toCopy := f.toGraphEmbedding.toCopy
  strictMono' := f.strictMono

@[simp]
theorem toOrderedCopy_apply (f : OrderedIndCopy F G) (a : W) : f.toOrderedCopy a = f a := rfl

/-- Identity ordered induced copy. -/
@[refl]
def id (G : SimpleGraph V) : OrderedIndCopy G G where
  toGraphEmbedding := SimpleGraph.Embedding.refl
  strictMono' := strictMono_id

@[simp]
theorem id_apply (G : SimpleGraph V) (a : V) : id G a = a := rfl

/-- Edge-set embedding induced by an `OrderedIndCopy`. -/
def mapEdge (f : OrderedIndCopy F G) (e : F.edgeSet) : G.edgeSet :=
  ⟨Sym2.map f e.1, f.toGraphEmbedding.map_mem_edgeSet_iff.mpr e.2⟩

@[simp]
theorem mapEdge_coe (f : OrderedIndCopy F G) (e : F.edgeSet) :
    (f.mapEdge e : Sym2 V) = Sym2.map f e.1 := rfl

theorem mapEdge_injective (f : OrderedIndCopy F G) : Function.Injective f.mapEdge := by
  intro e₁ e₂ h
  ext1
  exact Sym2.map.injective f.injective (congrArg Subtype.val h)

/-- Graph isomorphism between `F` and the induced subgraph on `Set.range f`. -/
noncomputable def isoInduceRange (f : OrderedIndCopy F G) : F ≃g G.induce (Set.range f) :=
  f.toGraphEmbedding.isoInduceRange

end OrderedIndCopy

end Basic

section Comp

variable {W V X : Type*} [Preorder W] [Preorder V] [Preorder X]
  {F : SimpleGraph W} {G : SimpleGraph V} {H : SimpleGraph X}

/-- Composition of ordered induced copies. -/
def OrderedIndCopy.comp (g : OrderedIndCopy G H) (f : OrderedIndCopy F G) : OrderedIndCopy F H where
  toGraphEmbedding := g.toGraphEmbedding.comp f.toGraphEmbedding
  strictMono' := g.strictMono.comp f.strictMono

@[simp]
theorem OrderedIndCopy.coe_comp (g : OrderedIndCopy G H) (f : OrderedIndCopy F G) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem OrderedIndCopy.comp_apply (g : OrderedIndCopy G H) (f : OrderedIndCopy F G) (a : W) :
    g.comp f a = g (f a) := rfl

@[simp]
theorem OrderedIndCopy.mapEdge_comp (g : OrderedIndCopy G H) (f : OrderedIndCopy F G)
    (e : F.edgeSet) :
    (g.comp f).mapEdge e = g.mapEdge (f.mapEdge e) := by
  ext1
  simp [Sym2.map_map]

end Comp

section Linear

variable {W₀ V₀ : Type*} [LinearOrder W₀] [Preorder V₀] {F₀ : SimpleGraph W₀} {G₀ : SimpleGraph V₀}

/-- Construct an `OrderedIndCopy` from a strictly monotone function on a linear order that
preserves and reflects adjacency. -/
def OrderedIndCopy.ofStrictMono (f : W₀ → V₀) (hmono : StrictMono f)
    (hadj : ∀ {u v}, G₀.Adj (f u) (f v) ↔ F₀.Adj u v) : OrderedIndCopy F₀ G₀ where
  toGraphEmbedding :=
    { toFun := f
      inj' := hmono.injective
      map_rel_iff' := hadj }
  strictMono' := hmono

@[simp]
theorem OrderedIndCopy.ofStrictMono_apply (f : W₀ → V₀) (hmono : StrictMono f)
    (hadj : ∀ {u v}, G₀.Adj (f u) (f v) ↔ F₀.Adj u v) (a : W₀) :
    OrderedIndCopy.ofStrictMono f hmono hadj a = f a := rfl

end Linear

section OrderIso

variable {W V₀ : Type*} [LinearOrder W] [LinearOrder V₀] {F : SimpleGraph W} {G₀ : SimpleGraph V₀}

/-- Order equivalence between `W` and `Set.range f` when `F` and `G` are linearly ordered. -/
noncomputable def OrderedIndCopy.orderIsoRange (f : OrderedIndCopy F G₀) : W ≃o Set.range f :=
  RelIso.ofSurjective
    ⟨⟨fun w => ⟨f w, Set.mem_range_self w⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩,
      fun {_ _} => f.strictMono.le_iff_le⟩
    (fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩)

end OrderIso

/-- On a finite linear order, two strictly monotone maps with the same range are equal. -/
theorem eq_of_strictMono_of_range_eq {W V : Type*} [Finite W] [LinearOrder W] [Preorder V]
    {f₁ f₂ : W → V} (h₁ : StrictMono f₁) (h₂ : StrictMono f₂)
    (hr : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  classical
  have : Fintype W := Fintype.ofFinite W
  by_contra hne
  let s : Finset W := Finset.univ.filter fun w => f₁ w ≠ f₂ w
  have hs : s.Nonempty := by
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  let w := s.min' hs
  have hw : f₁ w ≠ f₂ w := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hlt_or : f₁ w < f₂ w ∨ f₂ w < f₁ w := by
    obtain ⟨u, hu⟩ : f₁ w ∈ Set.range f₂ := hr ▸ Set.mem_range_self w
    rcases lt_trichotomy u w with huw | rfl | hwu
    · exact Or.inl (hu ▸ h₂ huw)
    · exact (hw hu.symm).elim
    · exact Or.inr (hu ▸ h₂ hwu)
  rcases hlt_or with hlt | hlt
  · obtain ⟨u, hu⟩ : f₁ w ∈ Set.range f₂ := hr ▸ Set.mem_range_self w
    have huw : u < w := h₂.lt_iff_lt.mp (hu.symm ▸ hlt)
    have hueq : f₁ u = f₂ u := by
      by_contra hnu
      exact not_lt_of_ge (Finset.min'_le s u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩)) huw
    exact absurd (hueq.trans hu) (ne_of_lt (h₁ huw))
  · obtain ⟨u, hu⟩ : f₂ w ∈ Set.range f₁ := hr.symm ▸ Set.mem_range_self w
    have huw : u < w := h₁.lt_iff_lt.mp (hu.symm ▸ hlt)
    have hueq : f₁ u = f₂ u := by
      by_contra hnu
      exact not_lt_of_ge (Finset.min'_le s u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩)) huw
    exact absurd (hueq.symm.trans hu) (ne_of_lt (h₂ huw))

/-- On a finite linear order, an `OrderedIndCopy` is uniquely determined by its vertex range. -/
theorem OrderedIndCopy.ext_range {W V : Type*} [Finite W] [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {G : SimpleGraph V} {f₁ f₂ : OrderedIndCopy F G}
    (hr : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  have hfun := eq_of_strictMono_of_range_eq f₁.strictMono f₂.strictMono hr
  exact OrderedIndCopy.ext fun a => congrFun hfun a

/-- Factor an ordered induced copy `g : OrderedIndCopy F H` through `ι : OrderedIndCopy B H`
whenever `Set.range g ⊆ Set.range ι`. -/
noncomputable def OrderedIndCopy.factor {W V X : Type*} [LinearOrder W] [LinearOrder V]
    [Preorder X] {F : SimpleGraph W} {B : SimpleGraph V} {H : SimpleGraph X}
    (ι : OrderedIndCopy B H) (g : OrderedIndCopy F H) (hsub : Set.range g ⊆ Set.range ι) :
    OrderedIndCopy F B :=
  OrderedIndCopy.ofStrictMono
    (fun w => Classical.choose (hsub (Set.mem_range_self w)))
    (fun a b hab => by
      have ha := Classical.choose_spec (hsub (Set.mem_range_self a))
      have hb := Classical.choose_spec (hsub (Set.mem_range_self b))
      refine ι.strictMono.lt_iff_lt.mp ?_
      rw [ha, hb]
      exact g.strictMono hab)
    (fun {u v} => by
      have hu := Classical.choose_spec (hsub (Set.mem_range_self u))
      have hv := Classical.choose_spec (hsub (Set.mem_range_self v))
      rw [← ι.map_adj_iff, hu, hv, g.map_adj_iff])

@[simp]
theorem OrderedIndCopy.comp_factor {W V X : Type*} [LinearOrder W] [LinearOrder V] [Preorder X]
    {F : SimpleGraph W} {B : SimpleGraph V} {H : SimpleGraph X}
    (ι : OrderedIndCopy B H) (g : OrderedIndCopy F H) (hsub : Set.range g ⊆ Set.range ι) :
    ι.comp (ι.factor g hsub) = g := by
  ext w
  exact Classical.choose_spec (hsub (Set.mem_range_self w))

end OrderedIndCopy

/-! ### 2. Edge Endpoints and Canonical Edge Colorings -/

section CanonicalColorings

section GeneralColorings

variable {W C : Type*}

/-- An edge coloring of `F` is monochromatic if all edges receive the same color. -/
def IsMonochromatic (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂

/-- An edge coloring of `F` is rainbow if distinct edges receive distinct colors. -/
def IsRainbow (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  Function.Injective φ

theorem isMonochromatic_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsMonochromatic F φ = ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂ := rfl

theorem isRainbow_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsRainbow F φ = Function.Injective φ := rfl

/-- Pull back an edge coloring of `H` along a graph embedding `f : F ↪g H`. -/
def pullbackColoring {V₀ : Type*} {F : SimpleGraph W} {H : SimpleGraph V₀} (f : F ↪g H)
    (φ : H.edgeSet → C) : F.edgeSet → C :=
  fun e => φ ⟨Sym2.map f e.1, f.map_mem_edgeSet_iff.mpr e.2⟩

@[simp]
theorem pullbackColoring_apply {V₀ : Type*} {F : SimpleGraph W} {H : SimpleGraph V₀}
    (f : F ↪g H) (φ : H.edgeSet → C) (e : F.edgeSet) :
    pullbackColoring f φ e = φ ⟨Sym2.map f e.1, f.map_mem_edgeSet_iff.mpr e.2⟩ := rfl

@[simp]
theorem pullbackColoring_comp [Preorder W] {V X : Type*} [Preorder V] [Preorder X]
    {F : SimpleGraph W} {B : SimpleGraph V} {H : SimpleGraph X}
    (g : OrderedIndCopy B H) (f : OrderedIndCopy F B) (φ : H.edgeSet → C) :
    pullbackColoring (g.comp f).toGraphEmbedding φ =
      pullbackColoring f.toGraphEmbedding (pullbackColoring g.toGraphEmbedding φ) := by
  ext e
  simp [Sym2.map_map]

end GeneralColorings

variable {W V C : Type*} [LinearOrder W]

/-- The smaller endpoint of an unordered pair in a linear order. -/
def edgeMin (e : Sym2 W) : W :=
  Sym2.lift ⟨fun a b => min a b, fun a b => min_comm a b⟩ e

/-- The larger endpoint of an unordered pair in a linear order. -/
def edgeMax (e : Sym2 W) : W :=
  Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩ e

theorem edgeMin_def (e : Sym2 W) :
    edgeMin e = Sym2.lift ⟨fun a b => min a b, fun a b => min_comm a b⟩ e := rfl

theorem edgeMax_def (e : Sym2 W) :
    edgeMax e = Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩ e := rfl

@[simp]
theorem edgeMin_mk (a b : W) : edgeMin s(a, b) = min a b := rfl

@[simp]
theorem edgeMax_mk (a b : W) : edgeMax s(a, b) = max a b := rfl

theorem edgeMin_le_edgeMax (e : Sym2 W) : edgeMin e ≤ edgeMax e := by
  induction e using Sym2.ind with | _ a b => exact min_le_max

theorem edgeMin_mem (e : Sym2 W) : edgeMin e ∈ e := by
  induction e using Sym2.ind with | _ a b =>
  rcases le_total a b with h | h <;> simp [h]

theorem edgeMax_mem (e : Sym2 W) : edgeMax e ∈ e := by
  induction e using Sym2.ind with | _ a b =>
  rcases le_total a b with h | h <;> simp [h]

@[simp]
theorem mk_edgeMin_edgeMax (e : Sym2 W) : s(edgeMin e, edgeMax e) = e := by
  induction e using Sym2.ind with | _ a b =>
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

theorem edgeMin_lt_edgeMax {F : SimpleGraph W} (e : F.edgeSet) :
    edgeMin e.1 < edgeMax e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet] at he
  exact lt_of_le_of_ne (edgeMin_le_edgeMax s(a, b)) fun h =>
    F.ne_of_adj he (by
      rcases le_total a b with hab | hab
      · simpa [min_eq_left hab, max_eq_right hab] using h
      · simpa [min_eq_right hab, max_eq_left hab] using h.symm)

@[simp]
theorem edgeMin_map_of_strictMono [LinearOrder V] {f : W → V} (hf : StrictMono f) (e : Sym2 W) :
    edgeMin (Sym2.map f e) = f (edgeMin e) := by
  induction e using Sym2.ind with | _ a b =>
  exact (hf.monotone.map_min).symm

@[simp]
theorem edgeMax_map_of_strictMono [LinearOrder V] {f : W → V} (hf : StrictMono f) (e : Sym2 W) :
    edgeMax (Sym2.map f e) = f (edgeMax e) := by
  induction e using Sym2.ind with | _ a b =>
  exact (hf.monotone.map_max).symm

/-- An edge coloring of `F` is min-colored if two edges share a color iff their smaller
endpoints coincide. -/
def IsMinColored (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂ ↔ edgeMin e₁.1 = edgeMin e₂.1

/-- An edge coloring of `F` is max-colored if two edges share a color iff their larger
endpoints coincide. -/
def IsMaxColored (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂ ↔ edgeMax e₁.1 = edgeMax e₂.1

/-- An edge coloring of an ordered graph `F` is canonical (Erdős–Rado) if it is monochromatic,
min-colored, max-colored, or rainbow. -/
def IsCanonical (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  IsMonochromatic F φ ∨ IsMinColored F φ ∨ IsMaxColored F φ ∨ IsRainbow F φ

/-- A coloring is non-strictly min-colored if edges with the same smaller endpoint share a color. -/
def IsNonStrictMinColored (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  ∀ e₁ e₂ : F.edgeSet, edgeMin e₁.1 = edgeMin e₂.1 → φ e₁ = φ e₂

/-- A coloring is non-strictly max-colored if edges with the same larger endpoint share a color. -/
def IsNonStrictMaxColored (F : SimpleGraph W) (φ : F.edgeSet → C) : Prop :=
  ∀ e₁ e₂ : F.edgeSet, edgeMax e₁.1 = edgeMax e₂.1 → φ e₁ = φ e₂

theorem isMinColored_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsMinColored F φ = ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂ ↔ edgeMin e₁.1 = edgeMin e₂.1 := rfl

theorem isMaxColored_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsMaxColored F φ = ∀ e₁ e₂ : F.edgeSet, φ e₁ = φ e₂ ↔ edgeMax e₁.1 = edgeMax e₂.1 := rfl

theorem isCanonical_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsCanonical F φ =
      (IsMonochromatic F φ ∨ IsMinColored F φ ∨ IsMaxColored F φ ∨ IsRainbow F φ) := rfl

theorem isNonStrictMinColored_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsNonStrictMinColored F φ =
      ∀ e₁ e₂ : F.edgeSet, edgeMin e₁.1 = edgeMin e₂.1 → φ e₁ = φ e₂ := rfl

theorem isNonStrictMaxColored_def (F : SimpleGraph W) (φ : F.edgeSet → C) :
    IsNonStrictMaxColored F φ =
      ∀ e₁ e₂ : F.edgeSet, edgeMax e₁.1 = edgeMax e₂.1 → φ e₁ = φ e₂ := rfl

@[simp]
theorem isCanonical_iff {F : SimpleGraph W} {φ : F.edgeSet → C} :
    IsCanonical F φ ↔
      IsMonochromatic F φ ∨ IsMinColored F φ ∨ IsMaxColored F φ ∨ IsRainbow F φ :=
  Iff.rfl

/-- Every edge coloring of a graph with at most one edge is monochromatic (and hence canonical). -/
theorem isCanonical_of_subsingleton_edgeSet {F : SimpleGraph W} [Subsingleton F.edgeSet]
    (φ : F.edgeSet → C) : IsCanonical F φ :=
  Or.inl fun e₁ e₂ => congrArg φ (Subsingleton.elim e₁ e₂)

/-- Every edge coloring of a graph with at most two edges is canonical. -/
theorem isCanonical_of_card_edgeSet_le_two {F : SimpleGraph W} [Fintype F.edgeSet]
    (hcard : Fintype.card F.edgeSet ≤ 2) (φ : F.edgeSet → C) : IsCanonical F φ := by
  by_cases hmono : IsMonochromatic F φ
  · exact Or.inl hmono
  · refine Or.inr (Or.inr (Or.inr fun e₁ e₂ hφ => ?_))
    by_contra hne
    apply hmono
    intro a b
    have hpair : ∀ x : F.edgeSet, x = e₁ ∨ x = e₂ := by
      intro x
      by_contra hx
      push Not at hx
      have h3 : ({e₁, e₂, x} : Finset F.edgeSet).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hx.2.symm]
        · simp [hne, hx.1.symm]
      have hle : ({e₁, e₂, x} : Finset F.edgeSet).card ≤ Fintype.card F.edgeSet :=
        Finset.card_le_univ _
      omega
    rcases hpair a with rfl | rfl <;> rcases hpair b with rfl | rfl <;> simp [hφ]

end CanonicalColorings

/-! ### 3. Clean Intersections, Systems, Homogeneity, Distance Preservation, Conformity -/

section Conformity

variable {W V C : Type*}

/-- Two vertex sets `S₁, S₂ ⊆ V` have a clean intersection in `H` if they intersect in at most one
vertex or in the two endpoints of a single edge of `H`. -/
def HasCleanIntersection (H : SimpleGraph V) (S₁ S₂ : Set V) : Prop :=
  (S₁ ∩ S₂).Subsingleton ∨ ∃ u v, H.Adj u v ∧ S₁ ∩ S₂ = {u, v}

theorem hasCleanIntersection_def (H : SimpleGraph V) (S₁ S₂ : Set V) :
    HasCleanIntersection H S₁ S₂ =
      ((S₁ ∩ S₂).Subsingleton ∨ ∃ u v, H.Adj u v ∧ S₁ ∩ S₂ = {u, v}) := rfl

@[simp]
theorem hasCleanIntersection_iff {H : SimpleGraph V} {S₁ S₂ : Set V} :
    HasCleanIntersection H S₁ S₂ ↔
      (S₁ ∩ S₂).Subsingleton ∨ ∃ u v, H.Adj u v ∧ S₁ ∩ S₂ = {u, v} := Iff.rfl

theorem HasCleanIntersection.symm {H : SimpleGraph V} {S₁ S₂ : Set V}
    (h : HasCleanIntersection H S₁ S₂) : HasCleanIntersection H S₂ S₁ := by
  simpa [HasCleanIntersection, Set.inter_comm] using h

theorem HasCleanIntersection.mono_left {H : SimpleGraph V} {S₁ S₁' S₂ : Set V}
    (hsub : S₁' ⊆ S₁) (h : HasCleanIntersection H S₁ S₂) : HasCleanIntersection H S₁' S₂ := by
  rcases h with hs | ⟨u, v, huv, heq⟩
  · exact Or.inl fun x hx y hy =>
      hs (Set.inter_subset_inter_left S₂ hsub hx) (Set.inter_subset_inter_left S₂ hsub hy)
  · have hsub2 : S₁' ∩ S₂ ⊆ {u, v} := heq ▸ Set.inter_subset_inter_left S₂ hsub
    by_cases hu : u ∈ S₁' ∩ S₂ <;> by_cases hv : v ∈ S₁' ∩ S₂
    · refine Or.inr ⟨u, v, huv, Set.Subset.antisymm hsub2 ?_⟩
      intro z hz
      rcases hz with rfl | rfl <;> assumption
    · refine Or.inl fun x hx y hy => ?_
      rcases hsub2 hx with rfl | rfl
      · rcases hsub2 hy with rfl | rfl
        · rfl
        · exact (hv hy).elim
      · exact (hv hx).elim
    · refine Or.inl fun x hx y hy => ?_
      rcases hsub2 hx with rfl | rfl
      · exact (hu hx).elim
      · rcases hsub2 hy with rfl | rfl
        · exact (hu hy).elim
        · rfl
    · refine Or.inl fun x hx => ?_
      rcases hsub2 hx with rfl | rfl
      · exact (hu hx).elim
      · exact (hv hx).elim

theorem HasCleanIntersection.mono_right {H : SimpleGraph V} {S₁ S₂ S₂' : Set V}
    (hsub : S₂' ⊆ S₂) (h : HasCleanIntersection H S₁ S₂) : HasCleanIntersection H S₁ S₂' :=
  (h.symm.mono_left hsub).symm

theorem HasCleanIntersection.ncard_le_two {H : SimpleGraph V} {S₁ S₂ : Set V}
    (h : HasCleanIntersection H S₁ S₂) : (S₁ ∩ S₂).ncard ≤ 2 := by
  classical
  rcases h with hs | ⟨u, v, _, heq⟩
  · by_cases he : S₁ ∩ S₂ = ∅
    · simp [he]
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr he
      have hsing : S₁ ∩ S₂ = {x} :=
        Set.Subset.antisymm (fun y hy => hs hy hx) (Set.singleton_subset_iff.mpr hx)
      simp [hsing]
  · rw [heq]
    exact (Set.ncard_insert_le u {v}).trans (by simp)

theorem HasCleanIntersection.of_le {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {S₁ S₂ : Set V}
    (h : HasCleanIntersection H₁ S₁ S₂) : HasCleanIntersection H₂ S₁ S₂ := by
  rcases h with hs | ⟨u, v, huv, heq⟩
  · exact Or.inl hs
  · exact Or.inr ⟨u, v, hle huv, heq⟩

/-- An ordered `F`-system `(B, ℬ_F)` consists of an ambient ordered graph `B` and a collection
of ordered induced copies of `F` in `B`. -/
structure OrderedFSystem [Preorder W] [Preorder V]
    (F : SimpleGraph W) (B : SimpleGraph V) where
  /-- The distinguished family of ordered induced copies of `F` in `B`. -/
  copies : Set (OrderedIndCopy F B)

/-- An edge coloring `φ` of `B` is `ℬ_F`-homogeneous if any two copies `f₁, f₂ ∈ ℬ_F` receive the
same color equivalence relation on `F.edgeSet`. -/
def IsHomogeneous [Preorder W] [Preorder V] {F : SimpleGraph W} {B : SimpleGraph V}
    (ℬ : Set (OrderedIndCopy F B)) (φ : B.edgeSet → C) : Prop :=
  ∀ f₁ ∈ ℬ, ∀ f₂ ∈ ℬ, ∀ e₁ e₂ : F.edgeSet,
    φ (f₁.mapEdge e₁) = φ (f₁.mapEdge e₂) ↔ φ (f₂.mapEdge e₁) = φ (f₂.mapEdge e₂)

theorem isHomogeneous_def [Preorder W] [Preorder V] {F : SimpleGraph W} {B : SimpleGraph V}
    (ℬ : Set (OrderedIndCopy F B)) (φ : B.edgeSet → C) :
    IsHomogeneous ℬ φ = (∀ f₁ ∈ ℬ, ∀ f₂ ∈ ℬ, ∀ e₁ e₂ : F.edgeSet,
      φ (f₁.mapEdge e₁) = φ (f₁.mapEdge e₂) ↔ φ (f₂.mapEdge e₁) = φ (f₂.mapEdge e₂)) := rfl

/-- The unique order isomorphism `Set.range f₁ ≃o Set.range f₂` sends `f₁` pointwise to `f₂`. -/
theorem OrderedIndCopy.orderIsoRange_comp_eq [Finite W] [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {B : SimpleGraph V} {f₁ f₂ : OrderedIndCopy F B}
    (η : Set.range f₁ ≃o Set.range f₂) :
    (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) = f₂ := by
  refine eq_of_strictMono_of_range_eq (fun x y hxy =>
    Subtype.coe_lt_coe.mpr (η.strictMono (Subtype.coe_lt_coe.mp (f₁.strictMono hxy))))
    f₂.strictMono ?_
  ext z
  refine ⟨fun ⟨w, hw⟩ => hw ▸ (η ⟨f₁ w, Set.mem_range_self w⟩).2, fun hz => ?_⟩
  obtain ⟨⟨y, w, rfl⟩, hy⟩ := η.surjective ⟨z, hz⟩
  exact ⟨w, congrArg Subtype.val hy⟩

theorem sym2_map_orderIso_mem_edgeSet [Finite W] [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {B : SimpleGraph V} {f₁ f₂ : OrderedIndCopy F B}
    (η : Set.range f₁ ≃o Set.range f₂) (e : F.edgeSet) :
    Sym2.map (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) e.1 ∈ B.edgeSet := by
  rw [OrderedIndCopy.orderIsoRange_comp_eq η]
  exact f₂.toGraphEmbedding.map_mem_edgeSet_iff.mpr e.2

/-- Equivalent formulation of `IsHomogeneous` using the unique order isomorphism
`η : Set.range f₁ ≃o Set.range f₂` between any two copies in `ℬ`. -/
theorem isHomogeneous_iff_orderIso [Finite W] [LinearOrder W] [LinearOrder V]
    {F : SimpleGraph W} {B : SimpleGraph V} {ℬ : Set (OrderedIndCopy F B)}
    {φ : B.edgeSet → C} :
    IsHomogeneous ℬ φ ↔
      ∀ f₁ ∈ ℬ, ∀ f₂ ∈ ℬ, ∀ (η : Set.range f₁ ≃o Set.range f₂),
        ∀ e₁ e₂ : F.edgeSet,
          φ (f₁.mapEdge e₁) = φ (f₁.mapEdge e₂) ↔
          φ ⟨Sym2.map (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) e₁.1,
              sym2_map_orderIso_mem_edgeSet η e₁⟩ =
          φ ⟨Sym2.map (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) e₂.1,
              sym2_map_orderIso_mem_edgeSet η e₂⟩ := by
  constructor
  · intro h f₁ hf₁ f₂ hf₂ η e₁ e₂
    have heq := OrderedIndCopy.orderIsoRange_comp_eq η
    have hmap : ∀ e : F.edgeSet,
        (⟨Sym2.map (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) e.1,
          sym2_map_orderIso_mem_edgeSet η e⟩ : B.edgeSet) = f₂.mapEdge e := fun e => by
      ext1
      simp [heq]
    rw [hmap e₁, hmap e₂]
    exact h f₁ hf₁ f₂ hf₂ e₁ e₂
  · intro h f₁ hf₁ f₂ hf₂ e₁ e₂
    let η : Set.range f₁ ≃o Set.range f₂ :=
      f₁.orderIsoRange.symm.trans f₂.orderIsoRange
    have heq := OrderedIndCopy.orderIsoRange_comp_eq η
    have hmap : ∀ e : F.edgeSet,
        (⟨Sym2.map (fun x => (η ⟨f₁ x, Set.mem_range_self x⟩).1) e.1,
          sym2_map_orderIso_mem_edgeSet η e⟩ : B.edgeSet) = f₂.mapEdge e := fun e => by
      ext1
      simp [heq]
    simpa [hmap e₁, hmap e₂] using h f₁ hf₁ f₂ hf₂ η e₁ e₂

/-- An induced copy `f : F ↪g B` is distance preserving if `B.edist (f x) (f y) = F.edist x y`
for all vertices `x, y : W`. -/
def IsDistancePreserving {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) : Prop :=
  ∀ x y : W, B.edist (f x) (f y) = F.edist x y

theorem isDistancePreserving_def {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) :
    IsDistancePreserving f = ∀ x y : W, B.edist (f x) (f y) = F.edist x y := rfl

@[simp]
theorem isDistancePreserving_iff {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) :
    IsDistancePreserving f ↔ ∀ x y : W, B.edist (f x) (f y) = F.edist x y := Iff.rfl

/-- An induced copy `f : F ↪g B` is `n`-induced in `B` if every path `p` in `B` of length `≤ n`
connecting distinct vertices `f x` and `f y` and not contained in `f` satisfies
`F.edist x y < p.length`. -/
def IsNInduced {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) (n : ℕ) : Prop :=
  ∀ ⦃x y : W⦄, x ≠ y → ∀ p : B.Walk (f x) (f y), p.IsPath →
    (∃ v ∈ p.support, v ∉ Set.range f) → p.length ≤ n → F.edist x y < p.length

theorem isNInduced_def {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) (n : ℕ) :
    IsNInduced f n = (∀ ⦃x y : W⦄, x ≠ y → ∀ p : B.Walk (f x) (f y), p.IsPath →
      (∃ v ∈ p.support, v ∉ Set.range f) → p.length ≤ n → F.edist x y < p.length) := rfl

private noncomputable def walkOfSupportSubsetRange {F : SimpleGraph W} {B : SimpleGraph V}
    (f : F ↪g B) :
    ∀ {u v : V} (p : B.Walk u v) {x y : W}, f x = u → f y = v →
      (∀ t ∈ p.support, t ∈ Set.range f) →
        { q : F.Walk x y // q.length = p.length }
  | _, _, .nil, x, y, hx, hy, _ => by
    have heq : x = y := f.injective (hx.trans hy.symm)
    subst heq
    exact ⟨.nil, rfl⟩
  | u, v, @Walk.cons _ _ _ w _ hadj p', x, y, hx, hy, hsupp => by
    have hw : w ∈ Set.range f := hsupp w (by simp)
    let z := Classical.choose hw
    have hz : f z = _ := Classical.choose_spec hw
    have hxz : F.Adj x z := f.map_adj_iff.mp (hx.symm ▸ hz.symm ▸ hadj)
    have hsupp' : ∀ t ∈ p'.support, t ∈ Set.range f := fun t ht =>
      hsupp t (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ ht)
    obtain ⟨q', hq'⟩ := walkOfSupportSubsetRange f p' hz hy hsupp'
    exact ⟨.cons hxz q', by simp [hq']⟩

/-- Any walk in `B` between vertices of `f` that stays inside `Set.range f` pulls back to `F`,
giving `F.edist x y ≤ p.length`. -/
theorem edist_le_length_of_support_subset_range {F : SimpleGraph W} {B : SimpleGraph V}
    (f : F ↪g B) {x y : W} {p : B.Walk (f x) (f y)}
    (hsupp : ∀ v ∈ p.support, v ∈ Set.range f) :
    F.edist x y ≤ p.length := by
  obtain ⟨q, hq⟩ := walkOfSupportSubsetRange f p rfl rfl hsupp
  exact hq ▸ q.edist_le

/-- Characterization of `IsNInduced` for arbitrary walks (without `IsPath` or `x ≠ y`). -/
theorem isNInduced_iff_walk {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) (n : ℕ) :
    IsNInduced f n ↔
      ∀ ⦃x y : W⦄ (p : B.Walk (f x) (f y)),
        (∃ v ∈ p.support, v ∉ Set.range f) → p.length ≤ n → F.edist x y < p.length := by
  classical
  refine ⟨fun h x y p ⟨v, hv, hvn⟩ hlen => ?_,
    fun h x y _ p _ hex hlen => h p hex hlen⟩
  by_cases hxy : x = y
  · subst hxy
    have hppos : 0 < p.length := by
      cases p with
      | nil => simp only [Walk.support_nil, List.mem_singleton] at hv; exact (hvn ⟨x, hv.symm⟩).elim
      | cons _ _ => simp
    simpa [SimpleGraph.edist_self] using (Nat.cast_pos.mpr hppos : (0 : ℕ∞) < p.length)
  · by_cases hbp : ∃ w ∈ p.bypass.support, w ∉ Set.range f
    · exact (h hxy p.bypass p.bypass_isPath hbp (p.length_bypass_le_length.trans hlen)).trans_le
        (ENat.natCast_le_natCast.mpr p.length_bypass_le_length)
    · push Not at hbp
      have hlen_lt : p.bypass.length < p.length := by
        have hsup_len : p.bypass.support.length < p.support.length := by
          have hsub : p.bypass.support ⊆ p.support := Walk.support_bypass_subset_support p
          have hnodup : p.bypass.support.Nodup := p.bypass_isPath.support_nodup
          have hsub_fin : p.bypass.support.toFinset ⊂ p.support.toFinset := by
            rw [Finset.ssubset_iff_of_subset (fun z hz => List.mem_toFinset.mpr
              (hsub (List.mem_toFinset.mp hz)))]
            exact ⟨v, List.mem_toFinset.mpr hv, fun hmem => hvn (hbp v (List.mem_toFinset.mp hmem))⟩
          have hcard_lt := Finset.card_lt_card hsub_fin
          have hlen_le := List.toFinset_card_le p.support
          rw [List.toFinset_card_of_nodup hnodup] at hcard_lt
          omega
        simp only [Walk.length_support] at hsup_len
        omega
      exact (edist_le_length_of_support_subset_range f hbp).trans_lt
        (ENat.natCast_lt_natCast.mpr hlen_lt)

/-- `IsNInduced` is antitone in `n`. -/
theorem IsNInduced.mono {F : SimpleGraph W} {B : SimpleGraph V} {f : F ↪g B} {m n : ℕ}
    (h : IsNInduced f n) (hmn : m ≤ n) : IsNInduced f m :=
  fun _ _ hne p hp hv hlen => h hne p hp hv (hlen.trans hmn)

/-- Every graph embedding is `1`-induced. -/
theorem isNInduced_one {F : SimpleGraph W} {B : SimpleGraph V} (f : F ↪g B) :
    IsNInduced f 1 := by
  intro x y _ p _ ⟨v, hv, hvn⟩ hlen
  have hmem : ∀ {u w : V} (q : B.Walk u w), q.length ≤ 1 →
      ∀ z ∈ q.support, z = u ∨ z = w := by
    intro u w q hq z hz
    cases q with
    | nil => simpa using hz
    | cons _ q' =>
      cases q' with
      | nil => simpa using hz
      | cons _ _ => simp at hq
  rcases hmem p hlen v hv with rfl | rfl
  · exact (hvn ⟨x, rfl⟩).elim
  · exact (hvn ⟨y, rfl⟩).elim

/-- If `f` is `n`-induced and `F.ediam ≤ n`, then `f` is distance preserving. -/
theorem isDistancePreserving_of_isNInduced {F : SimpleGraph W} {B : SimpleGraph V}
    {f : F ↪g B} {n : ℕ} (hind : IsNInduced f n) (hdiam : F.ediam ≤ n) :
    IsDistancePreserving f := by
  intro x y
  refine le_antisymm (f.toHom.edist_le x y) ?_
  by_contra! hlt
  have hle_n : B.edist (f x) (f y) ≤ n :=
    hlt.le.trans ((edist_le_ediam (G := F) (u := x) (v := y)).trans hdiam)
  have hne_top : B.edist (f x) (f y) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle_n
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
  have hplen : p.length ≤ n := ENat.natCast_le_natCast.mp (hp.symm ▸ hle_n)
  by_cases hsub : ∀ v ∈ p.support, v ∈ Set.range f
  · have hle := hp ▸ edist_le_length_of_support_subset_range f hsub
    exact not_le_of_gt hlt hle
  · push Not at hsub
    have hlt' := (isNInduced_iff_walk f n).mp hind p hsub hplen
    rw [hp] at hlt'
    exact lt_asymm hlt hlt'

/-- Composing a distance-preserving copy with an `n`-induced (or distance-preserving) copy. -/
theorem IsDistancePreserving.comp {X : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    {H : SimpleGraph X} {g : G ↪g H} {f : F ↪g G}
    (hg : IsDistancePreserving g) (hf : IsDistancePreserving f) :
    IsDistancePreserving (g.comp f) := fun x y =>
  (hg (f x) (f y)).trans (hf x y)

/-- Definition 2.3 (`def:conf`): an ordered `F`-system `(B, ℬ_F)` is `n`-conform if:
(i) copies in `ℬ_F` have clean intersections,
(ii) `ω(B) = ω(F)`,
(iii) `og(B) ≥ min(og(F), 2n + 1)`, and
(iv) every copy in `ℬ_F` is `n`-induced in `B`. -/
structure IsConform [Preorder W] [Preorder V] (F : SimpleGraph W) (B : SimpleGraph V)
    (ℬ : Set (OrderedIndCopy F B)) (n : ℕ) : Prop where
  /-- Pairwise intersections of copies in `ℬ` are clean. -/
  clean : ℬ.Pairwise (fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂))
  /-- `B` has the same clique number as `F`. -/
  cliqueNum_eq : B.cliqueNum = F.cliqueNum
  /-- The extended odd girth of `B` is at least `min (F.eoddGirth) (2 * n + 1)`. -/
  eoddGirth_ge : min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) ≤ B.eoddGirth
  /-- Every copy in `ℬ` is `n`-induced in `B`. -/
  nInduced : ∀ f ∈ ℬ, IsNInduced f.toGraphEmbedding n

/-- For a single copy `F` inside `F`, `(F, {id F})` is `n`-conform for all `n`. -/
theorem isConform_singleton [Preorder W] (F : SimpleGraph W) (n : ℕ) :
    IsConform F F {OrderedIndCopy.id F} n where
  clean := by
    intro f₁ h₁ f₂ h₂ hne
    rw [Set.mem_singleton_iff] at h₁ h₂
    exact (hne (h₁.trans h₂.symm)).elim
  cliqueNum_eq := rfl
  eoddGirth_ge := min_le_left _ _
  nInduced := by
    intro f hf x y _ p _ ⟨v, _, hvn⟩ _
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact (hvn ⟨v, rfl⟩).elim

end Conformity

/-! ### 4. Conglomerates, Clean Conglomerates, and Partition Arrows -/

section Conglomerates

variable {W V₁ V₂ : Type*}

/-- An ordered `(B, ℬ_F)`-conglomerate `(H, ℋ_B, ℋ_F)` (`Sec 2`): `ℋ_F` is a set of ordered
induced copies of `F` in `H`, and every `ι ∈ ℋ_B` is an ordered induced copy of `B` in `H`
forming an induced `F`-subsystem (`ι.comp f ∈ ℋ_F ↔ f ∈ ℬ_F`). -/
structure OrderedConglomerate [LinearOrder W] [LinearOrder V₁] [LinearOrder V₂]
    (F : SimpleGraph W) (B : SimpleGraph V₁) (H : SimpleGraph V₂)
    (ℬ_F : Set (OrderedIndCopy F B)) where
  /-- Copies of `F` in `H`. -/
  copiesF : Set (OrderedIndCopy F H)
  /-- Copies of `(B, ℬ_F)` as induced `F`-subsystems of `(H, copiesF)`. -/
  copiesB : Set (OrderedIndCopy B H)
  /-- Induced subsystem condition: `ι.comp f ∈ copiesF ↔ f ∈ ℬ_F`. -/
  isInducedSubsystem : ∀ ι ∈ copiesB, ∀ f : OrderedIndCopy F B, ι.comp f ∈ copiesF ↔ f ∈ ℬ_F

/-- Definition 5.1 (`dfn:54`): a `(B, ℬ_F)`-conglomerate `(H, ℋ_B, ℋ_F)` is clean if:
(i) `ℋ_F` has clean intersections,
(ii) for every `B⋆ ∈ ℋ_B` and `F⋆⋆ ∈ ℋ_F \ ℬ⋆_F`, `B⋆` and `F⋆⋆` intersect cleanly, and
(iii) for all distinct `B⋆, B⋆⋆ ∈ ℋ_B`, their intersection is clean or is a single copy of `F`
belonging to `ℬ⋆_F ∩ ℬ⋆⋆_F`. -/
structure IsCleanConglomerate [LinearOrder W] [LinearOrder V₁] [LinearOrder V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {H : SimpleGraph V₂}
    {ℬ_F : Set (OrderedIndCopy F B)} (cong : OrderedConglomerate F B H ℬ_F) : Prop where
  /-- Copies in `ℋ_F` have clean intersections. -/
  cleanF : cong.copiesF.Pairwise (fun f₁ f₂ => HasCleanIntersection H (Set.range f₁) (Set.range f₂))
  /-- `B⋆` and `F⋆⋆ ∉ ℬ⋆_F` have a clean intersection. -/
  cleanBF : ∀ ι ∈ cong.copiesB, ∀ g ∈ cong.copiesF,
    (¬ ∃ f ∈ ℬ_F, ι.comp f = g) → HasCleanIntersection H (Set.range ι) (Set.range g)
  /-- Distinct `B⋆, B⋆⋆ ∈ ℋ_B` intersect cleanly or in a shared copy `f ∈ ℬ⋆_F ∩ ℬ⋆⋆_F`. -/
  cleanBB : cong.copiesB.Pairwise fun ι₁ ι₂ =>
    HasCleanIntersection H (Set.range ι₁) (Set.range ι₂) ∨
      ∃ f₁ ∈ ℬ_F, ∃ f₂ ∈ ℬ_F, ι₁.comp f₁ = ι₂.comp f₂ ∧
        Set.range ι₁ ∩ Set.range ι₂ = Set.range (ι₁.comp f₁)

/-- Monochromaticity partition arrow `ℋ_B ⟶ (B, ℬ_F)^F_r` (`Sec 2`): for every `r`-coloring
of `ℋ_F`, there is `ι ∈ ℋ_B` whose copies `{ι.comp f | f ∈ ℬ_F}` are monochromatic. -/
def MonoArrow [LinearOrder W] [LinearOrder V₁] [LinearOrder V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {H : SimpleGraph V₂}
    {ℬ_F : Set (OrderedIndCopy F B)}
    (cong : OrderedConglomerate F B H ℬ_F) (r : ℕ) : Prop :=
  ∀ φ : cong.copiesF → Fin r, ∃ (ι : OrderedIndCopy B H) (hι : ι ∈ cong.copiesB),
    ∀ (f₁ : OrderedIndCopy F B) (hf₁ : f₁ ∈ ℬ_F) (f₂ : OrderedIndCopy F B) (hf₂ : f₂ ∈ ℬ_F),
      φ ⟨ι.comp f₁, (cong.isInducedSubsystem ι hι f₁).mpr hf₁⟩ =
      φ ⟨ι.comp f₂, (cong.isInducedSubsystem ι hι f₂).mpr hf₂⟩

theorem monoArrow_def [LinearOrder W] [LinearOrder V₁] [LinearOrder V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {H : SimpleGraph V₂}
    {ℬ_F : Set (OrderedIndCopy F B)} (cong : OrderedConglomerate F B H ℬ_F) (r : ℕ) :
    MonoArrow cong r =
      (∀ φ : cong.copiesF → Fin r, ∃ (ι : OrderedIndCopy B H) (hι : ι ∈ cong.copiesB),
        ∀ (f₁ : OrderedIndCopy F B) (hf₁ : f₁ ∈ ℬ_F) (f₂ : OrderedIndCopy F B) (hf₂ : f₂ ∈ ℬ_F),
          φ ⟨ι.comp f₁, (cong.isInducedSubsystem ι hι f₁).mpr hf₁⟩ =
          φ ⟨ι.comp f₂, (cong.isInducedSubsystem ι hι f₂).mpr hf₂⟩) := rfl

/-- Canonical Ramsey arrow `ℋ_F ⟶^* (F)` (`Sec 1.2`): every `ℕ`-coloring of `E(H)` produces a
canonically colored copy of `F` in `ℋ_F`. -/
def CanRamsey [LinearOrder W] [Preorder V₁]
    {F : SimpleGraph W} {H : SimpleGraph V₁} (ℋ_F : Set (OrderedIndCopy F H)) : Prop :=
  ∀ φ : H.edgeSet → ℕ, ∃ f ∈ ℋ_F, IsCanonical F (pullbackColoring f.toGraphEmbedding φ)

theorem canRamsey_def [LinearOrder W] [Preorder V₁]
    {F : SimpleGraph W} {H : SimpleGraph V₁} (ℋ_F : Set (OrderedIndCopy F H)) :
    CanRamsey ℋ_F = (∀ φ : H.edgeSet → ℕ, ∃ f ∈ ℋ_F,
      IsCanonical F (pullbackColoring f.toGraphEmbedding φ)) := rfl

@[simp]
theorem canRamsey_iff [LinearOrder W] [Preorder V₁]
    {F : SimpleGraph W} {H : SimpleGraph V₁} {ℋ_F : Set (OrderedIndCopy F H)} :
    CanRamsey ℋ_F ↔ ∀ φ : H.edgeSet → ℕ, ∃ f ∈ ℋ_F,
      IsCanonical F (pullbackColoring f.toGraphEmbedding φ) := Iff.rfl

/-- `CanRamsey ℋ_F` implies `ℋ_F` is nonempty. -/
theorem CanRamsey.nonempty [LinearOrder W] [Preorder V₁]
    {F : SimpleGraph W} {H : SimpleGraph V₁} {ℋ_F : Set (OrderedIndCopy F H)}
    (h : CanRamsey ℋ_F) : ℋ_F.Nonempty := by
  obtain ⟨f, hf, _⟩ := h (fun _ => 0)
  exact ⟨f, hf⟩

end Conglomerates

/-! ### 5. Graph Invariant Helpers (`cliqueNum` & `eoddGirth`) -/

section GraphInvariants

variable {W V : Type*} {G : SimpleGraph W} {H : SimpleGraph V}

/-- If `G` admits a homomorphism `π : G →g H` and `G` is finite, then `G.cliqueNum ≤ H.cliqueNum`.
-/
theorem cliqueNum_le_of_hom [Finite W] [Finite V] (π : G →g H) :
    G.cliqueNum ≤ H.cliqueNum := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn π (s : Set W) := fun a ha b hb hab => by
    by_contra hne
    have hadj : G.Adj a b := hs.isClique ha hb hne
    exact H.ne_of_adj (π.map_adj hadj) hab
  have hclq : H.IsClique ((s.image π : Finset V) : Set V) := by
    intro x hx y hy hne
    rw [Finset.coe_image, Set.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact π.map_adj (hs.isClique ha hb (fun hab => hne (congrArg π hab)))
  have hcard : (s.image π).card = G.cliqueNum := by
    rw [Finset.card_image_of_injOn hinj, hs.card_eq]
  exact hcard ▸ hclq.card_le_cliqueNum

/-- If `G ⊑ H` and `π : H →g G`, then `H.cliqueNum = G.cliqueNum`. -/
theorem cliqueNum_eq_of_copy_of_hom [Finite W] [Finite V] (f : G.Copy H) (π : H →g G) :
    H.cliqueNum = G.cliqueNum :=
  le_antisymm (cliqueNum_le_of_hom π) (by
    classical
    have : Fintype W := Fintype.ofFinite W
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hclq : H.IsClique ((s.image f : Finset V) : Set V) := by
      intro x hx y hy hne
      rw [Finset.coe_image, Set.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact f.toHom.map_adj (hs.isClique ha hb fun hab => hne (congrArg f hab))
    have hinj : Function.Injective (f : W → V) := f.injective
    have hcard : (s.image f).card = G.cliqueNum := by
      rw [Finset.card_image_of_injective s hinj, hs.card_eq]
    exact hcard ▸ hclq.card_le_cliqueNum)

/-- If `G ⊑ H` and `π : H →g G`, then `H.eoddGirth = G.eoddGirth`. -/
theorem eoddGirth_eq_of_copy_of_hom (f : G.Copy H) (π : H →g G) :
    H.eoddGirth = G.eoddGirth := by
  refine le_antisymm f.isContained.eoddGirth_le ?_
  rw [SimpleGraph.le_eoddGirth]
  intro a w _ hodd
  have hlen : (w.map π).length = w.length := w.length_map π
  exact (Walk.eoddGirth_le_length_of_odd (hlen.symm ▸ hodd)).trans_eq (by simp [hlen])

/-- Inducing a graph on a subset does not decrease its extended odd girth. -/
theorem eoddGirth_le_eoddGirth_induce (G : SimpleGraph W) (s : Set W) :
    G.eoddGirth ≤ (G.induce s).eoddGirth :=
  (IsIndContained.isContained ⟨Embedding.induce s⟩).eoddGirth_le

/-- A homomorphism `G →g H` gives `H.eoddGirth ≤ G.eoddGirth`. -/
theorem eoddGirth_le_of_hom (π : G →g H) : H.eoddGirth ≤ G.eoddGirth := by
  rw [SimpleGraph.le_eoddGirth]
  intro a w _ hodd
  have hlen : (w.map π).length = w.length := w.length_map π
  exact (Walk.eoddGirth_le_length_of_odd (hlen.symm ▸ hodd)).trans_eq (by simp [hlen])

end GraphInvariants

/-! ### 6. Deduction of Theorem 1.1 (`thm:main-simple`) from Theorem 2.4 (`thm:main`) -/

/-- Deducing `thm:main-simple` from an `n`-conform canonical Ramsey system (`thm:main`) for
`n = max (max F.diam ((F.oddGirth - 1) / 2)) 1`. -/
theorem main_implies_simple {W : Type*} [Finite W] [LinearOrder W] {F : SimpleGraph W}
    (hmain : ∀ n : ℕ, 1 ≤ n → ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (H : SimpleGraph V) (ℋ_F : Set (OrderedIndCopy F H)),
      IsConform F H ℋ_F n ∧ CanRamsey ℋ_F) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (H : SimpleGraph V) (ℋ_F : Set (OrderedIndCopy F H)),
      ℋ_F.Pairwise (fun f₁ f₂ => HasCleanIntersection H (Set.range f₁) (Set.range f₂)) ∧
      CanRamsey ℋ_F ∧
      H.cliqueNum = F.cliqueNum ∧
      (¬ F.IsBipartite → H.oddGirth = F.oddGirth) ∧
      (F.Connected → ∀ f ∈ ℋ_F, IsDistancePreserving f.toGraphEmbedding) := by
  let n : ℕ := max (max F.diam ((F.oddGirth - 1) / 2)) 1
  have hn : 1 ≤ n := le_max_right _ _
  obtain ⟨V, hVfin, hVord, H, ℋ_F, hconf, hcan⟩ := hmain n hn
  refine ⟨V, hVfin, hVord, H, ℋ_F, hconf.clean, hcan, hconf.cliqueNum_eq, ?_, ?_⟩
  · intro hnb
    have hodd : Odd F.oddGirth := F.odd_oddGirth hnb
    have h3 : 3 ≤ F.oddGirth := F.three_le_oddGirth hnb
    have hle_n : (F.oddGirth - 1) / 2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨k, hk⟩ := hodd
    have h2n1 : F.oddGirth ≤ 2 * n + 1 := by omega
    have heodd_le : F.eoddGirth ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
      rw [← F.natCast_oddGirth_eq_eoddGirth hnb]
      exact ENat.natCast_le_natCast.mpr h2n1
    have hge : F.eoddGirth ≤ H.eoddGirth := by
      calc F.eoddGirth = min F.eoddGirth ((2 * n + 1 : ℕ) : ℕ∞) := (min_eq_left heodd_le).symm
        _ ≤ H.eoddGirth := hconf.eoddGirth_ge
    obtain ⟨f₀, _⟩ := hcan.nonempty
    have hle : H.eoddGirth ≤ F.eoddGirth := f₀.toGraphEmbedding.isContained.eoddGirth_le
    have heq : H.eoddGirth = F.eoddGirth := le_antisymm hle hge
    rw [SimpleGraph.oddGirth_def, heq, ← F.oddGirth_def]
  · intro hconn f hf
    have : Nonempty W := hconn.nonempty
    have hed_ne_top : F.ediam ≠ ⊤ := F.connected_iff_ediam_ne_top.mp hconn
    have hdiam_eq : (F.diam : ℕ∞) = F.ediam := F.natCast_diam_eq_ediam_iff.mpr hed_ne_top
    have hdiam_le : F.ediam ≤ (n : ℕ∞) := by
      rw [← hdiam_eq]
      exact ENat.natCast_le_natCast.mpr ((le_max_left _ _).trans (le_max_left _ _))
    exact isDistancePreserving_of_isNInduced (hconf.nInduced f hf) hdiam_le

end Papers.arxiv_2606_16955
