module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist

import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Product Structure and Track Layouts

This module formalizes the graph-theoretic preliminaries from Section 2
of Michael A. Bekos, Giordano Da Lozzo, Petr Hliněný, and Michael Kaufmann,
*Product Structure Meets Track Layouts* (`arXiv:2608.27096`), reusing Mathlib's `SimpleGraph`,
`SimpleGraph.pathGraph`, `SimpleGraph.Copy`/`SimpleGraph.IsContained`, `SimpleGraph.edist`, and
`SimpleGraph.chromaticNumber`, together with `CslibFrontier`'s strong graph product
`SimpleGraph.strongProd` (`⊠`).

## Main definitions

- `graphPower`: the `i`-th distance power `G^i` of a simple graph `G` (distinct vertices at
  extended distance at most `i`).
- `IsPathGraph`: predicate characterizing finite path graphs isomorphic to `SimpleGraph.pathGraph p`
  for some `p ≥ 1`.
- `IsHorizontalEdge`, `IsVerticalEdge`, `IsForwardEdge`, `IsBackwardEdge`: the four-way edge
  partition of a strong product `X ⊠ Y` from Section 2 (`\ref{s:hor}`–`\ref{s:backward}` /
  `\ref{t:hor}`–`\ref{t:backward}`).
- `TrackAssignment`, `TrackAssignment.HasXCrossing`, `TrackLayout`, `HasTrackLayout`: `t`-track
  assignments, X-crossings, and `t`-track layouts.
- `etrackNumber`, `trackNumber`: the extended (`ℕ∞`) and finite (`ℕ`) track numbers `tn(G)`.

## Main results

- `graphPower_pathGraph_adj`, `graphPower_pathGraph_eq_top`: distance characterization of powers
  of paths and the identity `(pathGraph r)^(r - 1) = ⊤` (`K_r`).
- `chromaticNumber_graphPower_pathGraph_le`, `chromaticNumber_graphPower_pathGraph_eq`: exact
  chromatic number `χ(P^{2h}) = 2h + 1` (and in particular `χ(P^2) = 3`) from Section 3.
- `strongProdComm`, `strongProdAssoc`, `strongProdCongr`, `strongProdCopy`,
  `strongProd_adj_iff_four_classes`, `strongProd_four_classes_disjoint`: algebraic properties and
  4-way edge partition of `⊠`.
- `TrackLayout.comap`, `TrackLayout.relabelOfTrackEq`, `etrackNumber_mono_of_isContained`,
  `trackNumber_mono_of_isContained`, `chromaticNumber_le_etrackNumber`: structural API for track
  layouts and track numbers.
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2608_27096

/-! ### 1. Graph Distance Powers and Path Graphs -/

section GraphPower

variable {V W : Type*}

/-- The `i`-th distance power `G^i` of a simple graph `G`: two distinct vertices are adjacent if
and only if their extended graph distance in `G` is at most `i`. -/
def graphPower (G : SimpleGraph V) (i : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `graphPower`. -/
theorem graphPower_adj {G : SimpleGraph V} {i : ℕ} {u v : V} :
    (graphPower G i).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ i := by
  rfl

/-- For `i ≥ 1`, every graph is a subgraph of its `i`-th power (`G ⊆ G^i`). -/
theorem le_graphPower {G : SimpleGraph V} {i : ℕ} (hi : 1 ≤ i) : G ≤ graphPower G i := by
  intro u v huv
  rw [graphPower_adj]
  refine ⟨huv.ne, ?_⟩
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr huv]
  exact_mod_cast hi

/-- The `0`-th distance power of any graph is the edgeless graph `⊥`. -/
@[simp]
theorem graphPower_zero (G : SimpleGraph V) : graphPower G 0 = ⊥ := by
  ext u v
  simp only [graphPower_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hne hle
  have hzero : G.edist u v = 0 := le_antisymm (by simpa using hle) (bot_le)
  exact hne (SimpleGraph.edist_eq_zero_iff.mp hzero)

/-- The `1`-st distance power of any graph is the graph itself. -/
@[simp]
theorem graphPower_one (G : SimpleGraph V) : graphPower G 1 = G := by
  ext u v
  simp only [graphPower_adj]
  constructor
  · rintro ⟨hne, hle⟩
    have hpos : 0 < G.edist u v := SimpleGraph.edist_pos_of_ne hne
    have h1 : G.edist u v = 1 := by
      rcases eq_or_ne (G.edist u v) ⊤ with htop | hntop
      · rw [htop] at hle
        exact absurd hle (by simp)
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
        rw [← hn] at hpos hle ⊢
        have hpos' : 0 < n := by exact_mod_cast hpos
        have hle' : n ≤ 1 := by exact_mod_cast hle
        exact_mod_cast (show n = 1 by omega)
    exact SimpleGraph.edist_eq_one_iff_adj.mp h1
  · intro huv
    exact ⟨huv.ne, by rw [SimpleGraph.edist_eq_one_iff_adj.mpr huv]; exact le_rfl⟩

/-- Distance powers are monotone in the exponent. -/
@[gcongr]
theorem graphPower_mono {G : SimpleGraph V} {i j : ℕ} (hij : i ≤ j) :
    graphPower G i ≤ graphPower G j :=
  fun _ _ h ↦ by
    rw [graphPower_adj] at h ⊢
    exact ⟨h.1, h.2.trans (by exact_mod_cast hij)⟩

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism `G^i ≃g H^i`. -/
def graphPowerIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i : ℕ) :
    graphPower G i ≃g graphPower H i where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [graphPower_adj, RelIso.coe_fn_toEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      e.edist_eq]

@[simp]
theorem graphPowerIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i : ℕ)
    (u : V) : graphPowerIso e i u = e u := by
  rfl

/-- Along any walk in `pathGraph p`, the index difference is at most the walk length. -/
private theorem natDist_le_walk_length_pathGraph {p : ℕ} {u v : Fin p}
    (w : (SimpleGraph.pathGraph p).Walk u v) : Nat.dist u.val v.val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [SimpleGraph.pathGraph_adj] at hab
    rw [SimpleGraph.Walk.length_cons]
    have hstep : Nat.dist a.val b.val ≤ 1 := by
      simp only [Nat.dist]
      omega
    have htri := Nat.dist.triangle_inequality a.val b.val c.val
    omega

/-- Existence of a walk in `pathGraph p` of length `v.val - u.val` when `u ≤ v`. -/
private theorem exists_walk_pathGraph_of_le {p : ℕ} :
    ∀ (d : ℕ) (u v : Fin p), u.val + d = v.val →
      ∃ w : (SimpleGraph.pathGraph p).Walk u v, w.length = d
  | 0, u, v, h => by
    have huv : u = v := Fin.ext (by omega)
    subst huv
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, h => by
    let u' : Fin p := ⟨u.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph p).Adj u u' := by
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_le d u' v (by dsimp [u']; omega)
    exact ⟨.cons hadj w, by simp [hw]⟩

/-- The extended distance between vertices `u` and `v` in `pathGraph p` is
`Nat.dist u.val v.val`. -/
theorem edist_pathGraph {p : ℕ} (u v : Fin p) :
    (SimpleGraph.pathGraph p).edist u v = (Nat.dist u.val v.val : ℕ∞) := by
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_le (v.val - u.val) u v (by omega)
      have hdist : Nat.dist u.val v.val = v.val - u.val := by simp [Nat.dist]; omega
      rw [hdist, ← hw]
      exact SimpleGraph.edist_le w
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_of_le (u.val - v.val) v u (by omega)
      have hdist : Nat.dist u.val v.val = u.val - v.val := by simp [Nat.dist]; omega
      rw [SimpleGraph.edist_comm, hdist, ← hw]
      exact SimpleGraph.edist_le w
  · rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (natDist_le_walk_length_pathGraph w)

/-- Adjacency in the `h`-th power of a path graph `pathGraph p` is `u ≠ v ∧ |u - v| ≤ h`. -/
theorem graphPower_pathGraph_adj {p h : ℕ} {u v : Fin p} :
    (graphPower (SimpleGraph.pathGraph p) h).Adj u v ↔ u ≠ v ∧ Nat.dist u.val v.val ≤ h := by
  rw [graphPower_adj, edist_pathGraph]
  exact and_congr_right fun _ ↦ Nat.cast_le

/-- Equality or adjacency in `(pathGraph p)^h` is simply `Nat.dist u.val v.val ≤ h`. -/
theorem eq_or_graphPower_pathGraph_adj {p h : ℕ} {u v : Fin p} :
    (u = v ∨ (graphPower (SimpleGraph.pathGraph p) h).Adj u v) ↔ Nat.dist u.val v.val ≤ h := by
  rw [graphPower_pathGraph_adj]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- For `r ≥ 1`, the `(r - 1)`-th power of `pathGraph r` is the complete graph `K_r` (`⊤`). -/
theorem graphPower_pathGraph_eq_top {r : ℕ} (hr : 1 ≤ r) :
    graphPower (SimpleGraph.pathGraph r) (r - 1) = ⊤ := by
  ext u v
  rw [graphPower_pathGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  simp only [Nat.dist]
  omega

/-- The `2h`-th power of any path graph is `(2h + 1)`-colorable via `v ↦ v mod (2h + 1)`. -/
theorem colorable_graphPower_pathGraph (p h : ℕ) :
    (graphPower (SimpleGraph.pathGraph p) (2 * h)).Colorable (2 * h + 1) := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v : Fin p ↦ (⟨v.val % (2 * h + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * h + 1))) ?_⟩
  intro u v huv heq
  rw [graphPower_pathGraph_adj] at huv
  have hmod : u.val % (2 * h + 1) = v.val % (2 * h + 1) := congrArg Fin.val heq
  have hne : u.val ≠ v.val := fun hval ↦ huv.1 (Fin.ext hval)
  have hdist : Nat.dist u.val v.val ≤ 2 * h := huv.2
  simp only [Nat.dist] at hdist
  have hdiv : 2 * h + 1 ∣ (max u.val v.val - min u.val v.val) := by
    rcases le_total u.val v.val with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod
    · rw [max_eq_left hle, min_eq_right hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hpos : 0 < max u.val v.val - min u.val v.val := by omega
  have hle' : 2 * h + 1 ≤ max u.val v.val - min u.val v.val := Nat.le_of_dvd hpos hdiv
  omega

/-- The chromatic number of `P^{2h}` is at most `2h + 1` for every path `P`. -/
theorem chromaticNumber_graphPower_pathGraph_le (p h : ℕ) :
    (graphPower (SimpleGraph.pathGraph p) (2 * h)).chromaticNumber ≤ 2 * h + 1 := by
  exact_mod_cast (colorable_graphPower_pathGraph p h).chromaticNumber_le

/-- For a path `P` on `p ≥ 2h + 1` vertices, `χ(P^{2h}) = 2h + 1` (and in particular `χ(P^2) = 3`
when `h = 1`, `p ≥ 3`). -/
theorem chromaticNumber_graphPower_pathGraph_eq {p h : ℕ} (hp : 2 * h + 1 ≤ p) :
    (graphPower (SimpleGraph.pathGraph p) (2 * h)).chromaticNumber = 2 * h + 1 := by
  apply le_antisymm (chromaticNumber_graphPower_pathGraph_le p h)
  have hlow : ((2 * h + 1 : ℕ) : ℕ∞) ≤
      (graphPower (SimpleGraph.pathGraph p) (2 * h)).chromaticNumber := by
    refine SimpleGraph.le_chromaticNumber_of_pairwise_adj
      (ι := Fin (2 * h + 1)) (by simp)
      (fun i : Fin (2 * h + 1) ↦ (⟨i.val, lt_of_lt_of_le i.isLt hp⟩ : Fin p)) ?_
    intro i j hij
    rw [graphPower_pathGraph_adj]
    refine ⟨fun heq ↦ hij (Fin.ext (by simpa using congrArg Fin.val heq)), ?_⟩
    simp only [Nat.dist]
    omega
  exact_mod_cast hlow

/-- A simple graph `P` is a (finite) path graph if it is isomorphic to `SimpleGraph.pathGraph p`
for some `p ≥ 1`. -/
def IsPathGraph {U : Type*} (P : SimpleGraph U) : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ Nonempty (P ≃g SimpleGraph.pathGraph p)

/-- Characterization of `IsPathGraph`. -/
theorem isPathGraph_iff {U : Type*} {P : SimpleGraph U} :
    IsPathGraph P ↔ ∃ p : ℕ, 1 ≤ p ∧ Nonempty (P ≃g SimpleGraph.pathGraph p) :=
  Iff.rfl

/-- `SimpleGraph.pathGraph p` is a path graph whenever `1 ≤ p`. -/
theorem isPathGraph_pathGraph {p : ℕ} (hp : 1 ≤ p) : IsPathGraph (SimpleGraph.pathGraph p) :=
  ⟨p, hp, ⟨SimpleGraph.Iso.refl⟩⟩

/-- `IsPathGraph` is invariant under graph isomorphism. -/
theorem isPathGraph_iff_of_iso {U₁ U₂ : Type*} {P₁ : SimpleGraph U₁} {P₂ : SimpleGraph U₂}
    (e : P₁ ≃g P₂) : IsPathGraph P₁ ↔ IsPathGraph P₂ := by
  constructor
  · rintro ⟨p, hp, ⟨f⟩⟩
    exact ⟨p, hp, ⟨e.symm.trans f⟩⟩
  · rintro ⟨p, hp, ⟨f⟩⟩
    exact ⟨p, hp, ⟨e.trans f⟩⟩

end GraphPower

/-! ### 2. Strong Product Isomorphisms and Four-Way Edge Partition -/

section StrongProductAPI

variable {U V W U' V' W' : Type*}

/-- Strong product is commutative up to graph isomorphism: `X ⊠ Y ≃g Y ⊠ X`. -/
def strongProdComm (X : SimpleGraph U) (Y : SimpleGraph V) : X ⊠ Y ≃g Y ⊠ X where
  toEquiv := Equiv.prodComm U V
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.strongProd_adj, Equiv.prodComm_apply, ne_eq, Prod.swap_inj]
    tauto

@[simp]
theorem strongProdComm_apply (X : SimpleGraph U) (Y : SimpleGraph V) (x : U × V) :
    strongProdComm X Y x = (x.2, x.1) := by
  rfl

/-- Strong product is associative up to graph isomorphism: `(X ⊠ Y) ⊠ Z ≃g X ⊠ (Y ⊠ Z)`. -/
def strongProdAssoc (X : SimpleGraph U) (Y : SimpleGraph V) (Z : SimpleGraph W) :
    (X ⊠ Y) ⊠ Z ≃g X ⊠ (Y ⊠ Z) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' := by
    rintro ⟨⟨u₁, v₁⟩, w₁⟩ ⟨⟨u₂, v₂⟩, w₂⟩
    simp only [SimpleGraph.strongProd_adj, Equiv.prodAssoc_apply, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, h1, h23⟩
      have h23' : (v₁ = v₂ ∨ Y.Adj v₁ v₂) ∧ (w₁ = w₂ ∨ Z.Adj w₁ w₂) := by
        rcases h23 with ⟨hv, hw⟩ | ⟨_, hv, hw⟩
        · exact ⟨Or.inl hv, Or.inl hw⟩
        · exact ⟨hv, hw⟩
      refine ⟨fun ⟨⟨hu, hv⟩, hw⟩ ↦ hne ⟨hu, hv, hw⟩, ?_, h23'.2⟩
      by_cases huv : u₁ = u₂ ∧ v₁ = v₂
      · exact Or.inl huv
      · exact Or.inr ⟨huv, h1, h23'.1⟩
    · rintro ⟨hne, h12, h3⟩
      have h12' : (u₁ = u₂ ∨ X.Adj u₁ u₂) ∧ (v₁ = v₂ ∨ Y.Adj v₁ v₂) := by
        rcases h12 with ⟨hu, hv⟩ | ⟨_, hu, hv⟩
        · exact ⟨Or.inl hu, Or.inl hv⟩
        · exact ⟨hu, hv⟩
      refine ⟨fun ⟨hu, hv, hw⟩ ↦ hne ⟨⟨hu, hv⟩, hw⟩, h12'.1, ?_⟩
      by_cases hvw : v₁ = v₂ ∧ w₁ = w₂
      · exact Or.inl hvw
      · exact Or.inr ⟨hvw, h12'.2, h3⟩

@[simp]
theorem strongProdAssoc_apply (X : SimpleGraph U) (Y : SimpleGraph V) (Z : SimpleGraph W)
    (x : (U × V) × W) : strongProdAssoc X Y Z x = (x.1.1, (x.1.2, x.2)) := by
  rfl

/-- Functorial isomorphism of strong products from factor isomorphisms. -/
def strongProdCongr {X : SimpleGraph U} {X' : SimpleGraph U'} {Y : SimpleGraph V}
    {Y' : SimpleGraph V'} (eX : X ≃g X') (eY : Y ≃g Y') : X ⊠ Y ≃g X' ⊠ Y' where
  toEquiv := eX.toEquiv.prodCongr eY.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    simp only [SimpleGraph.strongProd_adj, Equiv.prodCongr_apply, Prod.map_apply, ne_eq,
      Prod.mk.injEq, RelIso.coe_fn_toEquiv, EmbeddingLike.apply_eq_iff_eq, eX.map_rel_iff,
      eY.map_rel_iff]

@[simp]
theorem strongProdCongr_apply {X : SimpleGraph U} {X' : SimpleGraph U'} {Y : SimpleGraph V}
    {Y' : SimpleGraph V'} (eX : X ≃g X') (eY : Y ≃g Y') (x : U × V) :
    strongProdCongr eX eY x = (eX x.1, eY x.2) := by
  rfl

/-- Functorial copy of strong products from factor copies. -/
def strongProdCopy {X : SimpleGraph U} {X' : SimpleGraph U'} {Y : SimpleGraph V}
    {Y' : SimpleGraph V'} (fX : X.Copy X') (fY : Y.Copy Y') : (X ⊠ Y).Copy (X' ⊠ Y') where
  toHom :=
    { toFun := fun p ↦ (fX p.1, fY p.2)
      map_rel' := by
        intro a b ⟨hne, h1, h2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro h
          simp only [Prod.mk.injEq] at h
          exact hne (Prod.ext (fX.injective h.1) (fY.injective h.2))
        · exact h1.imp (congrArg fX) (fun hadj ↦ fX.toHom.map_rel hadj)
        · exact h2.imp (congrArg fY) (fun hadj ↦ fY.toHom.map_rel hadj) }
  injective' a b h :=
    Prod.ext (fX.injective (congrArg Prod.fst h)) (fY.injective (congrArg Prod.snd h))

/-- Containment `⊑` is monotone in both factors of the strong product `⊠`. -/
theorem strongProd_isContained_mono {X : SimpleGraph U} {X' : SimpleGraph U'} {Y : SimpleGraph V}
    {Y' : SimpleGraph V'} (hX : X ⊑ X') (hY : Y ⊑ Y') : X ⊠ Y ⊑ X' ⊠ Y' := by
  obtain ⟨fX⟩ := hX
  obtain ⟨fY⟩ := hY
  exact ⟨strongProdCopy fX fY⟩

/-- Horizontal edge in `X ⊠ Y` (`\ref{s:hor}` / `\ref{t:hor}`): equal second coordinate, adjacent
first coordinates. -/
def IsHorizontalEdge (X : SimpleGraph U) (u v : U × V) : Prop :=
  X.Adj u.1 v.1 ∧ u.2 = v.2

/-- Vertical edge in `X ⊠ Y` (`\ref{s:vert}` / `\ref{t:vert}`): equal first coordinate, adjacent
second coordinates. -/
def IsVerticalEdge (Y : SimpleGraph V) (u v : U × V) : Prop :=
  u.1 = v.1 ∧ Y.Adj u.2 v.2

/-- Forward diagonal edge in `X ⊠ Y` (`\ref{s:forward}` / `\ref{t:forward}`): adjacent in both
factors with coordinates increasing in the same direction. -/
def IsForwardEdge [LinearOrder U] [LinearOrder V] (X : SimpleGraph U) (Y : SimpleGraph V)
    (u v : U × V) : Prop :=
  X.Adj u.1 v.1 ∧ Y.Adj u.2 v.2 ∧ ((u.1 < v.1 ∧ u.2 < v.2) ∨ (v.1 < u.1 ∧ v.2 < u.2))

/-- Backward diagonal edge in `X ⊠ Y` (`\ref{s:backward}` / `\ref{t:backward}`): adjacent in both
factors with coordinates moving in opposite directions. -/
def IsBackwardEdge [LinearOrder U] [LinearOrder V] (X : SimpleGraph U) (Y : SimpleGraph V)
    (u v : U × V) : Prop :=
  X.Adj u.1 v.1 ∧ Y.Adj u.2 v.2 ∧ ((u.1 < v.1 ∧ v.2 < u.2) ∨ (v.1 < u.1 ∧ u.2 < v.2))

/-- The four edge classes (horizontal, vertical, forward, backward) cover `(X ⊠ Y).Adj`
(Section 2, `L362`). -/
theorem strongProd_adj_iff_four_classes [LinearOrder U] [LinearOrder V]
    {X : SimpleGraph U} {Y : SimpleGraph V} {u v : U × V} :
    (X ⊠ Y).Adj u v ↔
      IsHorizontalEdge X u v ∨ IsVerticalEdge Y u v ∨
      IsForwardEdge X Y u v ∨ IsBackwardEdge X Y u v := by
  rw [SimpleGraph.strongProd_adj]
  constructor
  · rintro ⟨hne, h1 | h1, h2 | h2⟩
    · exact absurd (Prod.ext h1 h2) hne
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne h1.ne with h1lt | h1gt <;>
        rcases lt_or_gt_of_ne h2.ne with h2lt | h2gt
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨h1lt, h2lt⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨h1lt, h2gt⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨h1gt, h2lt⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr ⟨h1gt, h2gt⟩⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact ⟨fun h ↦ h1.ne (congrArg Prod.fst h), Or.inr h1, Or.inl h2⟩
    · exact ⟨fun h ↦ h2.ne (congrArg Prod.snd h), Or.inl h1, Or.inr h2⟩
    · exact ⟨fun h ↦ h1.ne (congrArg Prod.fst h), Or.inr h1, Or.inr h2⟩
    · exact ⟨fun h ↦ h1.ne (congrArg Prod.fst h), Or.inr h1, Or.inr h2⟩

/-- The four edge classes of `X ⊠ Y` are pairwise disjoint. -/
theorem strongProd_four_classes_disjoint [LinearOrder U] [LinearOrder V]
    {X : SimpleGraph U} {Y : SimpleGraph V} {u v : U × V} :
    (¬ (IsHorizontalEdge X u v ∧ IsVerticalEdge Y u v)) ∧
    (¬ (IsHorizontalEdge X u v ∧ IsForwardEdge X Y u v)) ∧
    (¬ (IsHorizontalEdge X u v ∧ IsBackwardEdge X Y u v)) ∧
    (¬ (IsVerticalEdge Y u v ∧ IsForwardEdge X Y u v)) ∧
    (¬ (IsVerticalEdge Y u v ∧ IsBackwardEdge X Y u v)) ∧
    (¬ (IsForwardEdge X Y u v ∧ IsBackwardEdge X Y u v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact h1.ne h2
  · rintro ⟨⟨_, h2⟩, ⟨_, hY, _⟩⟩; exact hY.ne h2
  · rintro ⟨⟨_, h2⟩, ⟨_, hY, _⟩⟩; exact hY.ne h2
  · rintro ⟨⟨h1, _⟩, ⟨hX, _, _⟩⟩; exact hX.ne h1
  · rintro ⟨⟨h1, _⟩, ⟨hX, _, _⟩⟩; exact hX.ne h1
  · rintro ⟨⟨_, _, hF⟩, ⟨_, _, hB⟩⟩
    rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact lt_asymm h2 h4
    · exact lt_asymm h1 h3
    · exact lt_asymm h1 h3
    · exact lt_asymm h2 h4

end StrongProductAPI

/-! ### 3. Track Assignments, X-Crossings, Track Layouts, and Track Numbers -/

section TrackLayouts

variable {V W : Type*}

/-- A `t`-track assignment of a simple graph `G` is a partition of `V` into `t` independent sets
`V_i = {v : V // track v = i}`, each equipped with a total order `order i`. -/
structure TrackAssignment (G : SimpleGraph V) (t : ℕ) where
  /-- The track index `i ∈ Fin t` assigned to each vertex. -/
  track : V → Fin t
  /-- Adjacent vertices lie on different tracks (each track is an independent set). -/
  valid : ∀ ⦃u v : V⦄, G.Adj u v → track u ≠ track v
  /-- The linear order `≺_i` on track `V_i`. -/
  order : ∀ i : Fin t, LinearOrder {v : V // track v = i}

/-- Every `t`-track assignment induces a proper `t`-coloring of `G`. -/
def TrackAssignment.toColoring {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t) :
    G.Coloring (Fin t) :=
  SimpleGraph.Coloring.mk A.track fun {_ _} h ↦ A.valid h

/-- Strict order `u ≺_i u'` between two vertices on track `i` in a track assignment `A`. -/
@[expose] def TrackAssignment.lt {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t) {i : Fin t}
    (u u' : {v : V // A.track v = i}) : Prop :=
  @LT.lt _ (A.order i).toLT u u'

/-- Strict track order `A.lt` is irreflexive. -/
theorem TrackAssignment.lt_irrefl {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t)
    {i : Fin t} (u : {v : V // A.track v = i}) : ¬ A.lt u u := by
  let _ := A.order i
  exact _root_.lt_irrefl u

/-- Strict track order `A.lt` is asymmetric. -/
theorem TrackAssignment.lt_asymm {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t)
    {i : Fin t} {u u' : {v : V // A.track v = i}} (h : A.lt u u') : ¬ A.lt u' u := by
  let _ := A.order i
  exact _root_.lt_asymm h

/-- Strict track order `A.lt` is transitive. -/
theorem TrackAssignment.lt_trans {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t)
    {i : Fin t} {u v w : {x : V // A.track x = i}} (h1 : A.lt u v) (h2 : A.lt v w) :
    A.lt u w := by
  let _ := A.order i
  exact _root_.lt_trans h1 h2

/-- Strict track order `A.lt` is trichotomous. -/
theorem TrackAssignment.lt_trichotomous {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t)
    {i : Fin t} (u u' : {v : V // A.track v = i}) : A.lt u u' ∨ u = u' ∨ A.lt u' u := by
  let _ := A.order i
  exact lt_trichotomy u u'

/-- An X-crossing in a track assignment `A` consists of two edges `(u, v)` and `(u', v')` such
that `u, u'` lie on the same track `V_i`, `v, v'` lie on a different track `V_j`, `u ≺_i u'`,
and `v' ≺_j v`. -/
def TrackAssignment.HasXCrossing {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t) : Prop :=
  ∃ (i j : Fin t) (u u' : {x : V // A.track x = i}) (v v' : {y : V // A.track y = j}),
    i ≠ j ∧ G.Adj u.1 v.1 ∧ G.Adj u'.1 v'.1 ∧ A.lt u u' ∧ A.lt v' v

/-- Characterization of `HasXCrossing` without the redundant `i ≠ j` clause (implied by
`A.valid` on edge `(u, v)`). -/
theorem TrackAssignment.hasXCrossing_iff {G : SimpleGraph V} {t : ℕ} {A : TrackAssignment G t} :
    A.HasXCrossing ↔
      ∃ (i j : Fin t) (u u' : {x : V // A.track x = i}) (v v' : {y : V // A.track y = j}),
        G.Adj u.1 v.1 ∧ G.Adj u'.1 v'.1 ∧ A.lt u u' ∧ A.lt v' v := by
  constructor
  · rintro ⟨i, j, u, u', v, v', _, huv, hu'v', h1, h2⟩
    exact ⟨i, j, u, u', v, v', huv, hu'v', h1, h2⟩
  · rintro ⟨i, j, u, u', v, v', huv, hu'v', h1, h2⟩
    have hij : i ≠ j := by
      rw [← u.2, ← v.2]
      exact A.valid huv
    exact ⟨i, j, u, u', v, v', hij, huv, hu'v', h1, h2⟩

/-- A `t`-track layout of `G` is a `t`-track assignment with no X-crossings. -/
structure TrackLayout (G : SimpleGraph V) (t : ℕ) extends TrackAssignment G t where
  /-- No two edges between the same pair of tracks form an X-crossing. -/
  no_xCrossing : ¬ toTrackAssignment.HasXCrossing

/-- Constructive `LinearOrder` on any subsingleton type (in particular empty or singleton
tracks). -/
@[instance_reducible]
private def subsingletonLinearOrder {α : Type*} [Subsingleton α] : LinearOrder α where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm a b _ _ := Subsingleton.elim a b
  le_total _ _ := Or.inl trivial
  lt_iff_le_not_ge _ _ := by simp
  toDecidableLE _ _ := isTrue trivial
  toDecidableEq a b := isTrue (Subsingleton.elim a b)
  toDecidableLT _ _ := isFalse id

/-- Pull back a `t`-track layout along a graph copy `f : G.Copy H`. -/
def TrackLayout.comap {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (L : TrackLayout H t) (f : G.Copy H) : TrackLayout G t where
  track v := L.track (f v)
  valid _ _ huv := L.valid (f.toHom.map_rel huv)
  order i :=
    @LinearOrder.lift' _ _ (L.order i)
      (fun x : {v : V // L.track (f v) = i} ↦ (⟨f x.1, x.2⟩ : {w : W // L.track w = i}))
      (fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)))
  no_xCrossing := by
    rintro ⟨i, j, u, u', v, v', hij, huv, hu'v', h1, h2⟩
    exact L.no_xCrossing ⟨i, j, ⟨f u.1, u.2⟩, ⟨f u'.1, u'.2⟩, ⟨f v.1, v.2⟩, ⟨f v'.1, v'.2⟩,
      hij, f.toHom.map_rel huv, f.toHom.map_rel hu'v', h1, h2⟩

/-- Track assignment of a pulled-back layout `L.comap f`. -/
@[simp]
theorem TrackLayout.comap_track {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (L : TrackLayout H t) (f : G.Copy H) (v : V) :
    (L.comap f).track v = L.track (f v) := by
  rfl

/-- Restrict a `t`-track layout to any subgraph `G ≤ H`. -/
def TrackLayout.ofLE {G H : SimpleGraph V} {t : ℕ} (L : TrackLayout H t) (h : G ≤ H) :
    TrackLayout G t :=
  L.comap (SimpleGraph.Copy.ofLE G H h)

/-- Track assignment of a subgraph restriction `L.ofLE h`. -/
@[simp]
theorem TrackLayout.ofLE_track {G H : SimpleGraph V} {t : ℕ} (L : TrackLayout H t) (h : G ≤ H)
    (v : V) : (L.ofLE h).track v = L.track v := by
  rfl

/-- Transport of `A.lt` along an equality of track indices. -/
theorem TrackAssignment.lt_cast {G : SimpleGraph V} {t : ℕ} (A : TrackAssignment G t)
    {i₁ i₂ : Fin t} (hi : i₁ = i₂) (u u' : {v : V // A.track v = i₁}) :
    A.lt u u' ↔
      A.lt (⟨u.1, u.2.trans hi⟩ : {v : V // A.track v = i₂})
        (⟨u'.1, u'.2.trans hi⟩ : {v : V // A.track v = i₂}) := by
  subst hi
  rfl

/-- Helper order on `{v : V // g v = j}` inherited from `L` when `g` refines `L.track`. -/
@[instance_reducible]
private noncomputable def relabelOrder {G : SimpleGraph V} {t t' : ℕ}
    (L : TrackLayout G t) (g : V → Fin t')
    (hg : ∀ u v : V, g u = g v → L.track u = L.track v) (j : Fin t') :
    LinearOrder {v : V // g v = j} :=
  @dite _ (Nonempty {v : V // g v = j}) (Classical.propDecidable _)
    (fun hne ↦
      @LinearOrder.lift' _ _ (L.order (L.track (Classical.choice hne).1))
        (fun x : {v : V // g v = j} ↦
          (⟨x.1, hg x.1 (Classical.choice hne).1 (x.2.trans (Classical.choice hne).2.symm)⟩ :
            {v : V // L.track v = L.track (Classical.choice hne).1}))
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)))
    (fun hne ↦
      let _ : Subsingleton {v : V // g v = j} := ⟨fun a _ ↦ False.elim (hne ⟨a⟩)⟩
      subsingletonLinearOrder)

/-- Strict inequality in `relabelOrder` agrees with `L.lt`. -/
private theorem relabelOrder_lt_iff {G : SimpleGraph V} {t t' : ℕ}
    (L : TrackLayout G t) (g : V → Fin t')
    (hg : ∀ u v : V, g u = g v → L.track u = L.track v) {j : Fin t'}
    (u u' : {v : V // g v = j}) :
    @LT.lt _ (relabelOrder L g hg j).toLT u u' ↔
      L.lt
        (⟨u.1, rfl⟩ : {x : V // L.track x = L.track u.1})
        (⟨u'.1, hg u'.1 u.1 (u'.2.trans u.2.symm)⟩ : {x : V // L.track x = L.track u.1}) := by
  have hne : Nonempty {v : V // g v = j} := ⟨u⟩
  have hord : relabelOrder L g hg j =
      @LinearOrder.lift' _ _ (L.order (L.track (Classical.choice hne).1))
        (fun x : {v : V // g v = j} ↦
          (⟨x.1, hg x.1 (Classical.choice hne).1 (x.2.trans (Classical.choice hne).2.symm)⟩ :
            {v : V // L.track v = L.track (Classical.choice hne).1}))
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) := by
    unfold relabelOrder
    exact dite_eq_left_of_eq_true (eq_true hne)
  rw [hord]
  exact L.toTrackAssignment.lt_cast (hg (Classical.choice hne).1 u.1
    ((Classical.choice hne).2.trans u.2.symm)) _ _

/-- Relabel (or refine / compress empty tracks of) a `t`-track layout along any map `g : V → Fin t'`
whose fibers refine the tracks of `L`. -/
noncomputable def TrackLayout.relabelOfTrackEq {G : SimpleGraph V} {t t' : ℕ}
    (L : TrackLayout G t) (g : V → Fin t')
    (hg : ∀ u v : V, g u = g v → L.track u = L.track v) : TrackLayout G t' where
  track := g
  valid _ _ huv hguv := L.valid huv (hg _ _ hguv)
  order := relabelOrder L g hg
  no_xCrossing := by
    rintro ⟨i, j, u, u', v, v', _, huv, hu'v', h1, h2⟩
    have h1' := (relabelOrder_lt_iff L g hg u u').mp h1
    have h2' := (relabelOrder_lt_iff L g hg v' v).mp h2
    have hv_eq : L.track v'.1 = L.track v.1 := hg v'.1 v.1 (v'.2.trans v.2.symm)
    have h2'' := (L.toTrackAssignment.lt_cast hv_eq _ _).mp h2'
    exact L.no_xCrossing ⟨L.track u.1, L.track v.1,
      ⟨u.1, rfl⟩, ⟨u'.1, hg u'.1 u.1 (u'.2.trans u.2.symm)⟩,
      ⟨v.1, rfl⟩, ⟨v'.1, hv_eq⟩,
      L.valid huv, huv, hu'v', h1', h2''⟩

/-- Every `t`-track layout gives a `t'`-track layout whenever `t ≤ t'`. -/
noncomputable def TrackLayout.castLE {G : SimpleGraph V} {t t' : ℕ}
    (L : TrackLayout G t) (hle : t ≤ t') : TrackLayout G t' :=
  L.relabelOfTrackEq (fun v ↦ Fin.castLE hle (L.track v)) fun _ _ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using h)

/-- Any finite graph on `V ≃ Fin n` admits a trivial `n`-track layout with singleton tracks. -/
def TrackLayout.ofEquiv (G : SimpleGraph V) {n : ℕ} (e : V ≃ Fin n) : TrackLayout G n where
  track := e
  valid _ _ huv h := huv.ne (e.injective h)
  order i :=
    let _ : Subsingleton {v : V // e v = i} :=
      ⟨fun a b ↦ Subtype.ext (e.injective (a.2.trans b.2.symm))⟩
    subsingletonLinearOrder
  no_xCrossing := by
    rintro ⟨i, _, u, u', _, _, _, _, _, h1, _⟩
    exact h1

/-- Predicate asserting that `G` admits a `t`-track layout. -/
def HasTrackLayout (G : SimpleGraph V) (t : ℕ) : Prop :=
  Nonempty (TrackLayout G t)

/-- Characterization of `HasTrackLayout`. -/
theorem hasTrackLayout_iff {G : SimpleGraph V} {t : ℕ} :
    HasTrackLayout G t ↔ Nonempty (TrackLayout G t) :=
  Iff.rfl

/-- `HasTrackLayout` is monotone in the number of tracks. -/
theorem HasTrackLayout.mono_tracks {G : SimpleGraph V} {t t' : ℕ}
    (h : HasTrackLayout G t) (hle : t ≤ t') : HasTrackLayout G t' :=
  let ⟨L⟩ := h
  ⟨L.castLE hle⟩

/-- `HasTrackLayout` transfers backwards along graph containment `G ⊑ H`. -/
theorem HasTrackLayout.of_isContained {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (hGH : G ⊑ H) (hH : HasTrackLayout H t) : HasTrackLayout G t :=
  let ⟨f⟩ := hGH
  let ⟨L⟩ := hH
  ⟨L.comap f⟩

/-- Every `t`-track layout implies `t`-colorability. -/
theorem HasTrackLayout.colorable {G : SimpleGraph V} {t : ℕ} (h : HasTrackLayout G t) :
    G.Colorable t :=
  let ⟨L⟩ := h
  ⟨L.toColoring⟩

/-- Every finite graph admits a `Fintype.card V`-track layout. -/
theorem hasTrackLayout_card [Fintype V] (G : SimpleGraph V) :
    HasTrackLayout G (Fintype.card V) :=
  ⟨TrackLayout.ofEquiv G (Fintype.equivFin V)⟩

/-- Any graph on an empty vertex type admits a `0`-track layout. -/
theorem hasTrackLayout_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    HasTrackLayout G 0 :=
  ⟨{ track := isEmptyElim
     valid := fun u ↦ isEmptyElim u
     order := fun i ↦ Fin.elim0 i
     no_xCrossing := fun ⟨i, _⟩ ↦ Fin.elim0 i }⟩

/-- The extended track number `etn(G) ∈ ℕ∞`: the minimum `t` such that `G` admits a `t`-track
layout, or `⊤` if no finite track layout exists. -/
noncomputable def etrackNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasTrackLayout G t), (t : ℕ∞)

/-- If `G` has a `t`-track layout, then `etrackNumber G ≤ t`. -/
theorem etrackNumber_le_of_hasTrackLayout {G : SimpleGraph V} {t : ℕ}
    (h : HasTrackLayout G t) : etrackNumber G ≤ t :=
  iInf₂_le t h

/-- If `G` has an explicit `t`-track layout `L`, then `etrackNumber G ≤ t`. -/
theorem etrackNumber_le_of_trackLayout {G : SimpleGraph V} {t : ℕ}
    (L : TrackLayout G t) : etrackNumber G ≤ t :=
  etrackNumber_le_of_hasTrackLayout ⟨L⟩

/-- Lower bound characterization of `etrackNumber`. -/
theorem le_etrackNumber_iff {G : SimpleGraph V} {k : ℕ∞} :
    k ≤ etrackNumber G ↔ ∀ t : ℕ, HasTrackLayout G t → k ≤ t := by
  simp [etrackNumber]

/-- If `etrackNumber G ≠ ⊤`, the minimum is attained by some `TrackLayout`. -/
theorem exists_trackLayout_of_etrackNumber_ne_top {G : SimpleGraph V}
    (h : etrackNumber G ≠ ⊤) :
    ∃ (t : ℕ), (t : ℕ∞) = etrackNumber G ∧ HasTrackLayout G t := by
  classical
  have hne : ∃ t : ℕ, HasTrackLayout G t := by
    by_contra hempty
    push Not at hempty
    apply h
    simp [etrackNumber, hempty]
  set t₀ := Nat.find hne
  have ht₀ : HasTrackLayout G t₀ := Nat.find_spec hne
  refine ⟨t₀, le_antisymm ?_ (etrackNumber_le_of_hasTrackLayout ht₀), ht₀⟩
  rw [le_etrackNumber_iff]
  intro t ht
  exact_mod_cast Nat.find_min' hne ht

/-- The extended track number is at most `Fintype.card V` on finite vertex types. -/
theorem etrackNumber_le_card [Fintype V] (G : SimpleGraph V) :
    etrackNumber G ≤ Fintype.card V :=
  etrackNumber_le_of_hasTrackLayout (hasTrackLayout_card G)

/-- Every finite graph has finite extended track number (`etrackNumber G ≠ ⊤`). -/
theorem etrackNumber_ne_top [Finite V] (G : SimpleGraph V) : etrackNumber G ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (etrackNumber_le_card G)

/-- Extended track number is monotone under graph containment `G ⊑ H`. -/
theorem etrackNumber_mono_of_isContained {G : SimpleGraph V} {H : SimpleGraph W}
    (hGH : G ⊑ H) : etrackNumber G ≤ etrackNumber H :=
  le_etrackNumber_iff.mpr fun _ ht ↦ etrackNumber_le_of_hasTrackLayout (ht.of_isContained hGH)

/-- Graph isomorphisms preserve `etrackNumber`. -/
theorem etrackNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    etrackNumber G = etrackNumber H :=
  le_antisymm (etrackNumber_mono_of_isContained e.isContained)
    (etrackNumber_mono_of_isContained e.symm.isContained)

/-- The chromatic number is a lower bound on the extended track number: `χ(G) ≤ etn(G)`. -/
theorem chromaticNumber_le_etrackNumber (G : SimpleGraph V) :
    G.chromaticNumber ≤ etrackNumber G :=
  le_etrackNumber_iff.mpr fun _ ht ↦ by exact_mod_cast ht.colorable.chromaticNumber_le

/-- The track number `tn(G) : ℕ` of a simple graph `G`: the minimum `t` such that `G` admits a
`t`-track layout (meaningful and exact for `[Finite V]`, where `etrackNumber G ≠ ⊤`). -/
noncomputable def trackNumber (G : SimpleGraph V) : ℕ :=
  (etrackNumber G).toNat

/-- On finite graphs, `(trackNumber G : ℕ∞) = etrackNumber G`. -/
@[norm_cast]
theorem coe_trackNumber [Finite V] (G : SimpleGraph V) :
    (trackNumber G : ℕ∞) = etrackNumber G :=
  ENat.natCast_toNat (etrackNumber_ne_top G)

/-- On finite graphs, admitting a `t`-track layout implies `trackNumber G ≤ t`. -/
theorem trackNumber_le_of_hasTrackLayout [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasTrackLayout G t) : trackNumber G ≤ t := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber]
  exact etrackNumber_le_of_hasTrackLayout h

/-- On finite graphs, an explicit `t`-track layout implies `trackNumber G ≤ t`. -/
theorem trackNumber_le_of_trackLayout [Finite V] {G : SimpleGraph V} {t : ℕ}
    (L : TrackLayout G t) : trackNumber G ≤ t :=
  trackNumber_le_of_hasTrackLayout ⟨L⟩

/-- Every finite graph attains its track number `tn(G)` via a `tn(G)`-track layout. -/
theorem exists_trackLayout_trackNumber [Finite V] (G : SimpleGraph V) :
    HasTrackLayout G (trackNumber G) := by
  obtain ⟨t, ht, hL⟩ := exists_trackLayout_of_etrackNumber_ne_top (etrackNumber_ne_top G)
  have hteq : t = trackNumber G := by
    rw [← ENat.natCast_inj, coe_trackNumber, ht]
  rwa [← hteq]

/-- On finite graphs, `trackNumber G ≤ k` iff `G` admits a `k`-track layout. -/
theorem trackNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    trackNumber G ≤ k ↔ HasTrackLayout G k :=
  ⟨fun h ↦ (exists_trackLayout_trackNumber G).mono_tracks h, trackNumber_le_of_hasTrackLayout⟩

/-- On finite graphs, `k ≤ trackNumber G` iff every track layout of `G` uses at least `k` tracks. -/
theorem le_trackNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ trackNumber G ↔ ∀ t, HasTrackLayout G t → k ≤ t := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, le_etrackNumber_iff]
  simp only [ENat.natCast_le_natCast]

/-- On finite graphs, `trackNumber G ≤ Fintype.card V`. -/
theorem trackNumber_le_card [Fintype V] (G : SimpleGraph V) :
    trackNumber G ≤ Fintype.card V :=
  trackNumber_le_of_hasTrackLayout (hasTrackLayout_card G)

/-- Track number is monotone under graph containment `G ⊑ H` for finite graphs. -/
theorem trackNumber_mono_of_isContained [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hGH : G ⊑ H) : trackNumber G ≤ trackNumber H := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, coe_trackNumber]
  exact etrackNumber_mono_of_isContained hGH

/-- Graph isomorphisms preserve `trackNumber` for finite graphs. -/
theorem trackNumber_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : trackNumber G = trackNumber H :=
  le_antisymm (trackNumber_mono_of_isContained e.isContained)
    (trackNumber_mono_of_isContained e.symm.isContained)

/-- The track number of the complete graph `K_r` is exactly `r`. -/
theorem trackNumber_completeGraph (r : ℕ) :
    trackNumber (⊤ : SimpleGraph (Fin r)) = r := by
  apply le_antisymm
  · simpa using trackNumber_le_card (⊤ : SimpleGraph (Fin r))
  · rw [le_trackNumber_iff]
    intro t ht
    have hcol := ht.colorable
    have hcard : Nat.card (Fin r) ≤ t :=
      hcol.card_le_of_pairwise_adj id fun _ _ hne ↦ hne
    simpa using hcard

/-- Any nonempty edgeless graph has track number `1`. -/
theorem trackNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    trackNumber (⊥ : SimpleGraph V) = 1 := by
  classical
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  apply le_antisymm
  · refine trackNumber_le_of_trackLayout
      { track := fun _ ↦ 0
        valid := fun _ _ h ↦ False.elim h
        order := fun _ ↦ LinearOrder.lift' Subtype.val Subtype.val_injective
        no_xCrossing := by
          rintro ⟨i, j, _, _, _, _, hij, _⟩
          exact hij (Subsingleton.elim i j) }
  · rw [le_trackNumber_iff]
    intro t ⟨L⟩
    have hne : Nonempty (Fin t) := ⟨L.track (Classical.arbitrary V)⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 (Classical.choice hne)

end TrackLayouts

end Papers.arxiv_2608_27096
