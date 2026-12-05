module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuanshu Wu, Zijian Deng, "Counterexamples
   to Clique Immersion Conjecture for Direct Products", arXiv:2605.28518,
   https://arxiv.org/abs/2605.28518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Sym.Card

/-!
# Clique Immersion Numbers and Bipartite Subdivided Complete Graphs $B_t^{(p,q)}$

This module formalizes the clique immersion number $\mathrm{im}(G)$, terminal degree and
connected-component obstructions for clique immersions, the direct-product clique immersion
conjecture of Collins, Heenehan, and McDonald, simultaneous single-edge subdivisions
`subdivideEdgeSet`, and the infinite family of connected bipartite counterexample factor graphs
$B_t^{(p,q)}$ (`bipartiteSubdividedClique p q`) with their vertex/edge counts, degrees, maximum
degree, explicit bipartition and part cardinalities, connectivity, and exact immersion number
$\mathrm{im}(B_t^{(p,q)}) = t$.

## Main declarations

* `Papers.arxiv_2605_28518.immersionNum`, `isImmersion_top_degree_ge`,
  `isImmersion_top_connectedComponentMk_eq`, `immersionNum_le_maxDegree_add_one`.
* `Papers.arxiv_2605_28518.DirectProductCliqueImmersionConjecture`,
  `directProductCliqueImmersionConjecture_iff`, `directProductCliqueImmersionConjecture_iff_int`.
* `Papers.arxiv_2605_28518.SubdivideVert`, `Papers.arxiv_2605_28518.subdivideEdgeSet`,
  `degree_subdivideEdgeSet_inl`, `degree_subdivideEdgeSet_inr`, `connected_subdivideEdgeSet`,
  `isStrongImmersion_subdivideEdgeSet_inl`.
* `Papers.arxiv_2605_28518.BipartiteSubdividedVert`,
  `Papers.arxiv_2605_28518.bipartiteSubdividedClique`, `partColor`,
  `isBipartiteWith_bipartiteSubdividedClique`, `card_bipartiteSubdividedVert`,
  `card_edgeFinset_bipartiteSubdividedClique`, `maxDegree_bipartiteSubdividedClique`,
  `connected_bipartiteSubdividedClique`, `immersionNum_bipartiteSubdividedClique`.

## Source correspondence

Chuanshu Wu and Zijian Deng, *Counterexamples to Clique Immersion Conjecture for Direct Products*,
`arXiv:2605.28518`: Section 1 (lines 96–143) and Section 2 (lines 160–215,
236–241).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_28518

open SimpleGraph
open scoped Finset

/-! ### 1. Clique Immersion Number `immersionNum` and Terminal Obstructions -/

section ImmersionNum

/-- The *(weak) clique immersion number* $\mathrm{im}(G)$ of a finite simple graph $G$: the largest
natural number $t$ such that $G$ contains a (weak) immersion of the complete graph $K_t$
(following `SimpleGraph.cliqueNum`, theorems requiring boundedness assume `[Finite V]`). -/
noncomputable def immersionNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | G.HasCliqueImmersion t}

theorem immersionNum_def {V : Type*} (G : SimpleGraph V) :
    immersionNum G = sSup {t : ℕ | G.HasCliqueImmersion t} := by rfl

/-- On any finite vertex type, the set of clique orders immersed in $G$ is bounded above. -/
theorem bddAbove_setOf_hasCliqueImmersion {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | G.HasCliqueImmersion t} := by
  have := Fintype.ofFinite V; exact ⟨Fintype.card V, fun _ ht ↦ ht.card_le⟩

/-- Every finite simple graph $G$ contains a $K_{\mathrm{im}(G)}$-immersion. -/
theorem hasCliqueImmersion_immersionNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.HasCliqueImmersion (immersionNum G) := by
  rw [immersionNum_def]
  exact Nat.sSup_mem ⟨0, G.hasCliqueImmersion_zero⟩ (bddAbove_setOf_hasCliqueImmersion G)

/-- Order characterization: $t \le \mathrm{im}(G)$ iff $G$ contains a $K_t$-immersion. -/
@[simp, grind =] theorem le_immersionNum_iff {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} :
    t ≤ immersionNum G ↔ G.HasCliqueImmersion t := by
  refine ⟨fun h ↦ (hasCliqueImmersion_immersionNum G).anti_le h, fun h ↦ ?_⟩
  rw [immersionNum_def]; exact le_csSup (bddAbove_setOf_hasCliqueImmersion G) h

/-- Strict upper bound characterization: $\mathrm{im}(G) < t$ iff $G$ has no $K_t$-immersion. -/
@[simp, grind =] theorem immersionNum_lt_iff {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} :
    immersionNum G < t ↔ ¬ G.HasCliqueImmersion t := by rw [← not_le, le_immersionNum_iff]

/-- Exact characterization: $\mathrm{im}(G) = t$ iff $G$ immerses $K_t$ and not $K_{t+1}$. -/
theorem immersionNum_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} :
    immersionNum G = t ↔ G.HasCliqueImmersion t ∧ ¬ G.HasCliqueImmersion (t + 1) := by
  rw [← le_immersionNum_iff, ← immersionNum_lt_iff]; omega

/-- Every finite nonempty simple graph has clique immersion number at least $1$. -/
theorem one_le_immersionNum {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ immersionNum G := le_immersionNum_iff.mpr G.hasCliqueImmersion_one

/-- The clique immersion number of a finite simple graph is at most its vertex cardinality. -/
theorem immersionNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    immersionNum G ≤ Fintype.card V := (hasCliqueImmersion_immersionNum G).card_le

/-- The clique immersion number of the complete graph on a finite type $V$ equals $|V|$. -/
@[simp] theorem immersionNum_top {V : Type*} [Fintype V] :
    immersionNum (⊤ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (immersionNum_le_card _) (le_immersionNum_iff.mpr ?_)
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let φ : Copy (⊤ : SimpleGraph (Fin (Fintype.card V))) (⊤ : SimpleGraph V) :=
    ⟨⟨e, fun hab ↦ e.injective.ne hab⟩, e.injective⟩
  exact φ.hasStrongTotallyOddImmersion.hasImmersion

/-- Subgraph monotonicity of the clique immersion number on a finite vertex type. -/
theorem immersionNum_mono {V : Type*} [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    immersionNum G ≤ immersionNum G' :=
  le_immersionNum_iff.mpr ((hasCliqueImmersion_immersionNum G).mono h)

/-- Graph isomorphisms preserve the clique immersion number. -/
theorem immersionNum_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    immersionNum G = immersionNum H := by simp only [immersionNum_def, e.hasCliqueImmersion_iff]

/-- Every terminal $f(i)$ of a $K_k$-immersion in $G$ has degree at least $k - 1$ in $G$. -/
theorem isImmersion_top_degree_ge {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsImmersion (⊤ : SimpleGraph (Fin k)) G f) (i : Fin k)
    [Fintype (G.neighborSet (f i))] : k - 1 ≤ G.degree (f i) := by
  have hcard : Fintype.card ((⊤ : SimpleGraph (Fin k)).neighborSet i) = k - 1 := by
    rw [card_neighborSet_eq_degree]
    have hset : (⊤ : SimpleGraph (Fin k)).neighborFinset i = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  rw [← card_neighborSet_eq_degree, ← hcard]
  exact Fintype.card_le_of_embedding (hf.neighborSetEmbedding i)

/-- Any two terminals $f(i)$ and $f(j)$ of a $K_k$-immersion in $G$ are reachable in $G$. -/
theorem isImmersion_top_reachable {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsImmersion (⊤ : SimpleGraph (Fin k)) G f) (i j : Fin k) : G.Reachable (f i) (f j) := by
  by_cases hij : i = j
  · subst hij; exact Reachable.refl _
  · rcases hf with ⟨_, P, _, _, _⟩; exact (P hij).reachable

/-- All terminals of a $K_k$-immersion in $G$ lie in the same connected component of $G$. -/
theorem isImmersion_top_connectedComponentMk_eq {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {f : Fin k → V} (hf : IsImmersion (⊤ : SimpleGraph (Fin k)) G f) (i j : Fin k) :
    G.connectedComponentMk (f i) = G.connectedComponentMk (f j) :=
  ConnectedComponent.eq.mpr (isImmersion_top_reachable hf i j)

/-- If $\Delta(G) + 1 < k$, then $G$ cannot contain a $K_k$-immersion. -/
theorem not_hasCliqueImmersion_of_maxDegree_add_one_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hdeg : G.maxDegree + 1 < k) :
    ¬ G.HasCliqueImmersion k := by
  rintro ⟨f, hf⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  have := isImmersion_top_degree_ge hf i₀; have := G.degree_le_maxDegree (f i₀); omega

/-- For every finite simple graph $G$, $\mathrm{im}(G) \le \Delta(G) + 1$. -/
theorem immersionNum_le_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : immersionNum G ≤ G.maxDegree + 1 := by
  by_contra h; rw [not_le] at h
  exact not_hasCliqueImmersion_of_maxDegree_add_one_lt h (hasCliqueImmersion_immersionNum G)

end ImmersionNum

/-! ### 2. Collins–Heenehan–McDonald Direct Product Clique Immersion Conjecture -/

section Conjecture

/-- The direct-product clique immersion conjecture of Collins, Heenehan, and McDonald (2023): for
every pair of finite nonempty simple graphs $G$ and $H$ with $\mathrm{im}(G) = t$ and
$\mathrm{im}(H) = r$, their direct (tensor) product satisfies
$\mathrm{im}(G \times H) \ge (t - 1)(r - 1) + 1$. -/
def DirectProductCliqueImmersionConjecture : Prop :=
  ∀ (n m : ℕ) [NeZero n] [NeZero m] (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (t r : ℕ), immersionNum G = t → immersionNum H = r →
      (t - 1) * (r - 1) + 1 ≤ immersionNum (G.tensorProd H)

theorem directProductCliqueImmersionConjecture_def :
    DirectProductCliqueImmersionConjecture =
      (∀ (n m : ℕ) [NeZero n] [NeZero m] (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
        (t r : ℕ), immersionNum G = t → immersionNum H = r →
          (t - 1) * (r - 1) + 1 ≤ immersionNum (G.tensorProd H)) := by rfl

@[simp, grind =] theorem directProductCliqueImmersionConjecture_iff_fin :
    DirectProductCliqueImmersionConjecture ↔
      ∀ (n m : ℕ) [NeZero n] [NeZero m] (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
        (t r : ℕ), immersionNum G = t → immersionNum H = r →
          (t - 1) * (r - 1) + 1 ≤ immersionNum (G.tensorProd H) := by rfl

private def comapEquivIso {α β : Type*} (G : SimpleGraph α) (e : β ≃ α) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

/-- Universe-polymorphic characterization of `DirectProductCliqueImmersionConjecture` ranging over
arbitrary finite nonempty vertex types `V : Type u` and `W : Type v`. -/
theorem directProductCliqueImmersionConjecture_iff.{u, v} :
    DirectProductCliqueImmersionConjecture ↔
      ∀ (V : Type u) (W : Type v) [Finite V] [Nonempty V] [Finite W] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (t r : ℕ),
        immersionNum G = t → immersionNum H = r →
          (t - 1) * (r - 1) + 1 ≤ immersionNum (G.tensorProd H) := by
  rw [directProductCliqueImmersionConjecture_iff_fin]
  constructor
  · intro hconj V W _ _ _ _ G H t r ht hr
    have := Fintype.ofFinite V; have := Fintype.ofFinite W
    let n := Fintype.card V; let m := Fintype.card W
    have : NeZero n := ⟨Fintype.card_ne_zero⟩; have : NeZero m := ⟨Fintype.card_ne_zero⟩
    let eG : G.comap (Fintype.equivFin V).symm ≃g G := comapEquivIso G (Fintype.equivFin V).symm
    let eH : H.comap (Fintype.equivFin W).symm ≃g H := comapEquivIso H (Fintype.equivFin W).symm
    exact immersionNum_congr (eG.tensorProdCongr eH) ▸ hconj n m _ _ t r
      ((immersionNum_congr eG).trans ht) ((immersionNum_congr eH).trans hr)
  · intro hpoly n m _ _ G H t r ht hr
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
    let eG : G.comap Equiv.ulift.{u} ≃g G := comapEquivIso G Equiv.ulift
    let eH : H.comap Equiv.ulift.{v} ≃g H := comapEquivIso H Equiv.ulift
    exact immersionNum_congr (eG.tensorProdCongr eH) ▸
      hpoly (ULift.{u} (Fin n)) (ULift.{v} (Fin m)) _ _ t r
        ((immersionNum_congr eG).trans ht) ((immersionNum_congr eH).trans hr)

/-- Integer-arithmetic characterization of `DirectProductCliqueImmersionConjecture`, expressing the
lower bound $((t : \mathbb{Z}) - 1)((r : \mathbb{Z}) - 1) + 1 \le \mathrm{im}(G \times H)$ without
natural-number subtraction. -/
theorem directProductCliqueImmersionConjecture_iff_int.{u, v} :
    DirectProductCliqueImmersionConjecture ↔
      ∀ (V : Type u) (W : Type v) [Finite V] [Nonempty V] [Finite W] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (t r : ℕ),
        immersionNum G = t → immersionNum H = r →
          ((t : ℤ) - 1) * ((r : ℤ) - 1) + 1 ≤ (immersionNum (G.tensorProd H) : ℤ) := by
  rw [directProductCliqueImmersionConjecture_iff.{u, v}]
  refine forall_congr' fun V ↦ forall_congr' fun W ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun G ↦ forall_congr' fun H ↦ forall_congr' fun t ↦
    forall_congr' fun r ↦ imp_congr_right fun ht ↦ imp_congr_right fun hr ↦ ?_
  have ht1 : 1 ≤ t := ht ▸ one_le_immersionNum G
  have hr1 : 1 ≤ r := hr ▸ one_le_immersionNum H
  have hcast : (((t - 1) * (r - 1) + 1 : ℕ) : ℤ) = ((t : ℤ) - 1) * ((r : ℤ) - 1) + 1 := by
    push_cast [ht1, hr1]; rfl
  rw [← hcast, Nat.cast_le]

end Conjecture

/-! ### 3. Simultaneous Single-Edge Subdivision `subdivideEdgeSet` -/

section SubdivideEdgeSet

/-- Vertex type of the simultaneous single-edge subdivision of a simple graph $G$ on $V$ along a
set $S \subseteq \mathrm{Sym}^2(V)$: original vertices `Sum.inl v` together with one subdivision
vertex `Sum.inr e` for each edge $e \in E(G) \cap S$. -/
abbrev SubdivideVert (V : Type*) (G : SimpleGraph V) (S : Set (Sym2 V)) : Type _ :=
  V ⊕ {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S}

/-- Simultaneous single-edge subdivision of a simple graph $G$ along a subset
$S \subseteq \mathrm{Sym}^2(V)$: edges of $G$ outside $S$ remain direct edges between `.inl`
vertices, whereas each edge $e \in E(G) \cap S$ becomes a length-$2$ path through `.inr e`. -/
def subdivideEdgeSet {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    SimpleGraph (SubdivideVert V G S) where
  Adj
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ S
    | .inl u, .inr e => u ∈ e.1
    | .inr e, .inl v => v ∈ e.1
    | .inr _, .inr _ => False
  symm := by
    refine ⟨fun a b ↦ ?_⟩; cases a <;> cases b
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
    · exact id
    · exact id
    · exact id
  loopless := by
    refine ⟨fun a ↦ ?_⟩; cases a
    · rintro ⟨h1, _⟩; exact h1.ne rfl
    · exact id

theorem subdivideEdgeSet_def {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (a b : SubdivideVert V G S) :
    (subdivideEdgeSet G S).Adj a b =
      match a, b with
      | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ S
      | .inl u, .inr e => u ∈ e.1
      | .inr e, .inl v => v ∈ e.1
      | .inr _, .inr _ => False := by rfl

@[simp, grind =] theorem subdivideEdgeSet_adj_inl_inl {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {u v : V} :
    (subdivideEdgeSet G S).Adj (.inl u) (.inl v) ↔ G.Adj u v ∧ s(u, v) ∉ S := by rfl

@[simp, grind =] theorem subdivideEdgeSet_adj_inl_inr {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {u : V} {e : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S}} :
    (subdivideEdgeSet G S).Adj (.inl u) (.inr e) ↔ u ∈ e.1 := by rfl

@[simp, grind =] theorem subdivideEdgeSet_adj_inr_inl {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {e : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S}} {v : V} :
    (subdivideEdgeSet G S).Adj (.inr e) (.inl v) ↔ v ∈ e.1 := by rfl

@[simp, grind =] theorem subdivideEdgeSet_adj_inr_inr {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {e₁ e₂ : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S}} :
    (subdivideEdgeSet G S).Adj (.inr e₁) (.inr e₂) ↔ False := by rfl

instance instDecidableRelSubdivideEdgeSetAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set (Sym2 V)) [DecidablePred (· ∈ S)] :
    DecidableRel (subdivideEdgeSet G S).Adj
  | .inl _, .inl _ => decidable_of_iff' _ subdivideEdgeSet_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff' _ subdivideEdgeSet_adj_inl_inr
  | .inr _, .inl _ => decidable_of_iff' _ subdivideEdgeSet_adj_inr_inl
  | .inr _, .inr _ => decidable_of_iff' _ subdivideEdgeSet_adj_inr_inr

private noncomputable def neighborSetSubdivideEdgeSetInlEquiv {V : Type*} (G : SimpleGraph V)
    (S : Set (Sym2 V)) (v : V) :
    (subdivideEdgeSet G S).neighborSet (.inl v) ≃ G.neighborSet v where
  toFun
    | ⟨.inl u, h⟩ => ⟨u, h.1⟩
    | ⟨.inr e, hv⟩ =>
      ⟨Sym2.Mem.other hv, by
        have he : e.1 ∈ G.edgeSet := e.2.1; rwa [← Sym2.other_spec hv, G.mem_edgeSet] at he⟩
  invFun u := by
    classical
    exact if hs : s(v, u.1) ∈ S then
      ⟨.inr ⟨s(v, u.1), G.mem_edgeSet.mpr u.2, hs⟩, Sym2.mem_mk_left v u.1⟩
    else ⟨.inl u.1, u.2, hs⟩
  left_inv := by
    rintro ⟨u | ⟨e, heG, heS⟩, h⟩
    · simp only [subdivideEdgeSet_adj_inl_inl, mem_neighborSet] at h
      classical ext; simp [dite_eq_right h.2]
    · simp only [subdivideEdgeSet_adj_inl_inr, mem_neighborSet] at h
      classical have hspec : s(v, Sym2.Mem.other h) = e := Sym2.other_spec h
      ext; simp [hspec, heS]
  right_inv := by
    rintro ⟨u, huv⟩; classical ext
    by_cases hs : s(v, u) ∈ S
    · simp only [dite_eq_left hs]
      exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left v u))
    · simp [dite_eq_right hs]

/-- Subdividing any subset of edges preserves the degree of every original vertex. -/
theorem degree_subdivideEdgeSet_inl {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) (v : V)
    [Fintype ((subdivideEdgeSet G S).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (subdivideEdgeSet G S).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborSetSubdivideEdgeSetInlEquiv G S v)

private noncomputable def neighborSetSubdivideEdgeSetInrEquiv {V : Type*} (G : SimpleGraph V)
    (S : Set (Sym2 V)) (e : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S}) :
    Fin 2 ≃ (subdivideEdgeSet G S).neighborSet (.inr e) := by
  classical
  let a : V := (Quot.out e.1).1; let b : V := (Quot.out e.1).2
  have hab_eq : s(a, b) = e.1 := Quot.out_eq e.1
  have ha : (subdivideEdgeSet G S).Adj (.inr e) (.inl a) := by
    rw [subdivideEdgeSet_adj_inr_inl, ← hab_eq]; exact Sym2.mem_mk_left a b
  have hb : (subdivideEdgeSet G S).Adj (.inr e) (.inl b) := by
    rw [subdivideEdgeSet_adj_inr_inl, ← hab_eq]; exact Sym2.mem_mk_right a b
  have hab_ne : a ≠ b := by
    have he : e.1 ∈ G.edgeSet := e.2.1; rw [← hab_eq, G.mem_edgeSet] at he; exact he.ne
  refine
    { toFun := fun i ↦ if i = 0 then ⟨.inl a, ha⟩ else ⟨.inl b, hb⟩
      invFun := fun | ⟨.inl u, _⟩ => if u = a then 0 else 1 | ⟨.inr _, h⟩ => False.elim h
      left_inv := fun i ↦ by fin_cases i <;> simp [hab_ne.symm]
      right_inv := ?_ }
  rintro ⟨u | e', h⟩
  · simp only [mem_neighborSet, subdivideEdgeSet_adj_inr_inl, ← hab_eq, Sym2.mem_iff] at h
    rcases h with rfl | rfl <;> simp [hab_ne.symm]
  · exact False.elim h

/-- Every subdivision vertex `.inr e` in `subdivideEdgeSet G S` has degree $2$. -/
theorem degree_subdivideEdgeSet_inr {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V))
    (e : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S})
    [Fintype ((subdivideEdgeSet G S).neighborSet (.inr e))] :
    (subdivideEdgeSet G S).degree (.inr e) = 2 := by
  rw [← card_neighborSet_eq_degree,
    ← Fintype.card_congr (neighborSetSubdivideEdgeSetInrEquiv G S e), Fintype.card_fin]

private lemma reachable_subdivideEdgeSet_inl_of_adj {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {u v : V} (huv : G.Adj u v) :
    (subdivideEdgeSet G S).Reachable (.inl u) (.inl v) := by
  classical
  by_cases hs : s(u, v) ∈ S
  · let e : {e : Sym2 V // e ∈ G.edgeSet ∧ e ∈ S} := ⟨s(u, v), G.mem_edgeSet.mpr huv, hs⟩
    exact ((subdivideEdgeSet_adj_inl_inr (e := e)).mpr (Sym2.mem_mk_left u v)).reachable.trans
      ((subdivideEdgeSet_adj_inr_inl (e := e)).mpr (Sym2.mem_mk_right u v)).reachable
  · exact (subdivideEdgeSet_adj_inl_inl.mpr ⟨huv, hs⟩).reachable

private lemma reachable_subdivideEdgeSet_inl {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (h : G.Reachable u v) : (subdivideEdgeSet G S).Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (reachable_subdivideEdgeSet_inl_of_adj hadj).trans ih

/-- Simultaneous single-edge subdivision preserves connectedness. -/
theorem connected_subdivideEdgeSet {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hG : G.Connected) : (subdivideEdgeSet G S).Connected := by
  have : Nonempty (SubdivideVert V G S) := ⟨.inl hG.nonempty.some⟩
  have anchor : ∀ x : SubdivideVert V G S,
      ∃ u : V, (subdivideEdgeSet G S).Reachable x (.inl u) := by
    rintro (u | e)
    · exact ⟨u, Reachable.refl _⟩
    · exact ⟨(Quot.out e.1).1,
        (subdivideEdgeSet_adj_inr_inl.mpr (Sym2.out_fst_mem e.1)).reachable⟩
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨u, hx⟩ := anchor x; obtain ⟨w, hy⟩ := anchor y
  exact hx.trans ((reachable_subdivideEdgeSet_inl (hG u w)).trans hy.symm)

private def subdividedTwoStepWalk {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (h : G.Adj u v) (hs : s(u, v) ∈ S) :
    (subdivideEdgeSet G S).Walk (.inl u) (.inl v) :=
  Walk.cons
    ((subdivideEdgeSet_adj_inl_inr (e := ⟨s(u, v), G.mem_edgeSet.mpr h, hs⟩)).mpr
      (Sym2.mem_mk_left u v))
    (Walk.cons
      ((subdivideEdgeSet_adj_inr_inl (e := ⟨s(u, v), G.mem_edgeSet.mpr h, hs⟩)).mpr
        (Sym2.mem_mk_right u v)) .nil)

private def directSubdivideWalk {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (h : G.Adj u v) (hs : s(u, v) ∉ S) :
    (subdivideEdgeSet G S).Walk (.inl u) (.inl v) :=
  Walk.cons (subdivideEdgeSet_adj_inl_inl.mpr ⟨h, hs⟩) .nil

private noncomputable def subdivideEdgeWalk {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    ⦃u v : V⦄ (h : G.Adj u v) : (subdivideEdgeSet G S).Walk (.inl u) (.inl v) := by
  classical exact if hs : s(u, v) ∈ S then subdividedTwoStepWalk h hs else directSubdivideWalk h hs

private lemma mem_edges_subdivideEdgeWalk {V : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {u v : V} (h : G.Adj u v) {z : Sym2 (SubdivideVert V G S)}
    (hz : z ∈ (subdivideEdgeWalk (S := S) h).edges) :
    (∃ (hs : s(u, v) ∈ S) (x : V),
      z = s(.inl x, .inr ⟨s(u, v), G.mem_edgeSet.mpr h, hs⟩)) ∨
    (s(u, v) ∉ S ∧ z = s(.inl u, .inl v)) := by
  classical
  unfold subdivideEdgeWalk at hz; split_ifs at hz with hs
  · refine Or.inl ⟨hs, ?_⟩; unfold subdividedTwoStepWalk at hz
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨u, rfl⟩
    · exact ⟨v, Sym2.eq_swap⟩
  · refine Or.inr ⟨hs, ?_⟩; unfold directSubdivideWalk at hz
    simpa only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] using hz

/-- The canonical inclusion `Sum.inl : V → SubdivideVert V G S` extends to a strong immersion of
$G$ in `subdivideEdgeSet G S`. -/
theorem isStrongImmersion_subdivideEdgeSet_inl {V : Type*} (G : SimpleGraph V)
    (S : Set (Sym2 V)) : IsStrongImmersion G (subdivideEdgeSet G S) Sum.inl := by
  classical
  refine IsStrongImmersion.of_unsymmetrized Sum.inl_injective
    (subdivideEdgeWalk (G := G) (S := S)) ?_ ?_ ?_
  · intro u v h; unfold subdivideEdgeWalk; split_ifs with hs
    · unfold subdividedTwoStepWalk; exact Walk.IsPath.mk' (by simp [h.ne])
    · exact Walk.IsPath.of_adj (subdivideEdgeSet_adj_inl_inl.mpr ⟨h, hs⟩)
  · intro u v h w hw; unfold subdivideEdgeWalk at hw; split_ifs at hw with hs
    · unfold subdividedTwoStepWalk at hw
      simpa only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, Sum.inl.injEq] using hw
    · unfold directSubdivideWalk at hw
      simpa only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sum.inl.injEq] using hw
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases mem_edges_subdivideEdgeWalk h₁ hz₁ with ⟨hs₁, x₁, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases mem_edges_subdivideEdgeWalk h₂ hz₂ with ⟨hs₂, x₂, heq⟩ | ⟨_, heq⟩
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hr⟩ | ⟨hl, _⟩
      · injection hr with hr'; exact hne (congrArg Subtype.val hr')
      · exact Sum.inl_ne_inr hl
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hr⟩ | ⟨_, hr⟩ <;> exact Sum.inr_ne_inl hr
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, hr⟩ | ⟨hl, _⟩ <;> exact Sum.inl_ne_inr ‹_›
    · exact hne (Sym2.map.injective Sum.inl_injective heq)

/-- The canonical inclusion `Sum.inl : V → SubdivideVert V G S` extends to a weak immersion of
$G$ in `subdivideEdgeSet G S`. -/
theorem isImmersion_subdivideEdgeSet_inl {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) :
    IsImmersion G (subdivideEdgeSet G S) Sum.inl :=
  (isStrongImmersion_subdivideEdgeSet_inl G S).isImmersion

end SubdivideEdgeSet

/-! ### 4. The Bipartite Subdivided Complete Graph Family $B_t^{(p,q)}$ -/

section BipartiteSubdividedClique

/-- Set of intra-part unordered pairs in `Fin p ⊕ Fin q` (both entries in the same summand). -/
def intraPartEdgeSet (p q : ℕ) : Set (Sym2 (Fin p ⊕ Fin q)) :=
  Sym2.fromRel (r := fun x y ↦ x.isLeft = y.isLeft) ⟨fun _ _ h ↦ h.symm⟩

theorem intraPartEdgeSet_def (p q : ℕ) :
    intraPartEdgeSet p q =
      Sym2.fromRel (r := fun x y ↦ x.isLeft = y.isLeft) ⟨fun _ _ h ↦ h.symm⟩ := by rfl

instance instDecidablePredIntraPartEdgeSet (p q : ℕ) :
    DecidablePred (· ∈ intraPartEdgeSet p q) := by
  rw [intraPartEdgeSet_def]; exact Sym2.fromRel.decidablePred _

@[simp, grind =] theorem mem_intraPartEdgeSet_mk {p q : ℕ} {x y : Fin p ⊕ Fin q} :
    s(x, y) ∈ intraPartEdgeSet p q ↔ (x.isLeft = y.isLeft) := by
  rw [intraPartEdgeSet_def]; exact Sym2.fromRel_prop

/-- Subtype of subdivided intra-part edges of $K_{p+q}$ on `Fin p ⊕ Fin q`. -/
abbrev IntraPartSubdivEdge (p q : ℕ) : Type :=
  {e : Sym2 (Fin p ⊕ Fin q) //
    e ∈ (⊤ : SimpleGraph (Fin p ⊕ Fin q)).edgeSet ∧ e ∈ intraPartEdgeSet p q}

/-- Vertex type of the bipartite subdivided complete graph $B_t^{(p,q)}$ on `Fin p ⊕ Fin q`. -/
abbrev BipartiteSubdividedVert (p q : ℕ) : Type :=
  SubdivideVert (Fin p ⊕ Fin q) (⊤ : SimpleGraph (Fin p ⊕ Fin q)) (intraPartEdgeSet p q)

/-- The bipartite subdivided complete graph $B_t^{(p,q)}$ (where $p + q = t$), obtained from the
complete graph on `Fin p ⊕ Fin q` by subdividing once every edge within `Fin p` or within `Fin q`
while leaving all edges between `Fin p` and `Fin q` unchanged. -/
def bipartiteSubdividedClique (p q : ℕ) : SimpleGraph (BipartiteSubdividedVert p q) :=
  subdivideEdgeSet (⊤ : SimpleGraph (Fin p ⊕ Fin q)) (intraPartEdgeSet p q)

theorem bipartiteSubdividedClique_def (p q : ℕ) :
    bipartiteSubdividedClique p q =
      subdivideEdgeSet (⊤ : SimpleGraph (Fin p ⊕ Fin q)) (intraPartEdgeSet p q) := by rfl

instance instDecidableRelBipartiteSubdividedCliqueAdj (p q : ℕ) :
    DecidableRel (bipartiteSubdividedClique p q).Adj := by
  rw [bipartiteSubdividedClique_def]; infer_instance

/-- Two branch vertices `.inl x` and `.inl y` in `bipartiteSubdividedClique p q` are adjacent iff
they lie in opposite branch parts (`x.isLeft ≠ y.isLeft`). -/
@[simp, grind =] theorem bipartiteSubdividedClique_adj_inl_inl {p q : ℕ} {x y : Fin p ⊕ Fin q} :
    (bipartiteSubdividedClique p q).Adj (.inl x) (.inl y) ↔ x.isLeft ≠ y.isLeft := by
  rw [bipartiteSubdividedClique_def, subdivideEdgeSet_adj_inl_inl, top_adj,
    mem_intraPartEdgeSet_mk]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hxy ↦ h (congrArg Sum.isLeft hxy), h⟩⟩

@[simp, grind =] theorem bipartiteSubdividedClique_adj_inl_inr {p q : ℕ} {u : Fin p ⊕ Fin q}
    {e : IntraPartSubdivEdge p q} :
    (bipartiteSubdividedClique p q).Adj (.inl u) (.inr e) ↔ u ∈ e.1 := by rfl

@[simp, grind =] theorem bipartiteSubdividedClique_adj_inr_inl {p q : ℕ}
    {e : IntraPartSubdivEdge p q} {v : Fin p ⊕ Fin q} :
    (bipartiteSubdividedClique p q).Adj (.inr e) (.inl v) ↔ v ∈ e.1 := by rfl

@[simp, grind =] theorem bipartiteSubdividedClique_adj_inr_inr {p q : ℕ}
    {e₁ e₂ : IntraPartSubdivEdge p q} :
    (bipartiteSubdividedClique p q).Adj (.inr e₁) (.inr e₂) ↔ False := by rfl

/-- Boolean test identifying unordered pairs in `Sym2 (Fin p ⊕ Fin q)` with both endpoints in
`Fin p`. -/
def isSubdivEdgeA {p q : ℕ} : Sym2 (Fin p ⊕ Fin q) → Bool :=
  Sym2.lift ⟨fun x y ↦ x.isLeft && y.isLeft, fun _ _ ↦ Bool.and_comm _ _⟩

@[simp, grind =] theorem isSubdivEdgeA_mk {p q : ℕ} (x y : Fin p ⊕ Fin q) :
    isSubdivEdgeA s(x, y) = (x.isLeft && y.isLeft) := by rfl

private def classifySym2Sum {α β : Type*} : Sym2 (α ⊕ β) → Option (Sym2 α ⊕ Sym2 β) :=
  Sym2.lift
    ⟨fun x y ↦ match x, y with
      | .inl a₁, .inl a₂ => some (.inl s(a₁, a₂))
      | .inr b₁, .inr b₂ => some (.inr s(b₁, b₂))
      | .inl _, .inr _ | .inr _, .inl _ => none,
     fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

/-- Canonical equivalence splitting the subdivided intra-part edges of $K_{p+q}$ into the
off-diagonal unordered pairs of `Fin p` and the off-diagonal unordered pairs of `Fin q`. -/
def intraPartSubdivEquiv (p q : ℕ) :
    IntraPartSubdivEdge p q ≃
      {e : Sym2 (Fin p) // ¬ e.IsDiag} ⊕ {e : Sym2 (Fin q) // ¬ e.IsDiag} where
  toFun e :=
    match h : classifySym2Sum e.1 with
    | some (.inl eA) => Sum.inl ⟨eA, by
        rcases e with ⟨e, he₁, _⟩; induction e using Sym2.ind with
        | _ x y =>
          rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
            simp only [classifySym2Sum, Sym2.lift_mk, Option.some.injEq, Sum.inl.injEq,
              reduceCtorEq] at h
          subst h; rw [mem_edgeSet, top_adj] at he₁
          simpa [Sym2.mk_isDiag_iff] using fun hxy ↦ he₁ (congrArg Sum.inl hxy)⟩
    | some (.inr eB) => Sum.inr ⟨eB, by
        rcases e with ⟨e, he₁, _⟩; induction e using Sym2.ind with
        | _ x y =>
          rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;>
            simp only [classifySym2Sum, Sym2.lift_mk, Option.some.injEq, Sum.inr.injEq,
              reduceCtorEq] at h
          subst h; rw [mem_edgeSet, top_adj] at he₁
          simpa [Sym2.mk_isDiag_iff] using fun hxy ↦ he₁ (congrArg Sum.inr hxy)⟩
    | none => False.elim (by
        rcases e with ⟨e, _, he₂⟩; induction e using Sym2.ind with
        | _ x y => cases x <;> cases y <;> simp [classifySym2Sum] at h he₂)
  invFun
    | .inl eA => ⟨eA.1.map Sum.inl, by
        rcases eA with ⟨eA, heA⟩
        induction eA using Sym2.ind with | _ a₁ a₂ => rw [Sym2.mk_isDiag_iff] at heA; simp [heA]⟩
    | .inr eB => ⟨eB.1.map Sum.inr, by
        rcases eB with ⟨eB, heB⟩
        induction eB using Sym2.ind with | _ b₁ b₂ => rw [Sym2.mk_isDiag_iff] at heB; simp [heB]⟩
  left_inv := by
    rintro ⟨e, he₁, he₂⟩; induction e using Sym2.ind with
    | _ x y => cases x <;> cases y <;> simp [classifySym2Sum] at he₂ ⊢
  right_inv := by
    rintro (⟨eA, _⟩ | ⟨eB, _⟩)
    · induction eA using Sym2.ind with | _ _ _ => simp [classifySym2Sum]
    · induction eB using Sym2.ind with | _ _ _ => simp [classifySym2Sum]

private lemma isSubdivEdgeA_inv_inl {p q : ℕ} (eA : {e : Sym2 (Fin p) // ¬ e.IsDiag}) :
    isSubdivEdgeA ((intraPartSubdivEquiv p q).symm (.inl eA)).1 = true := by
  rcases eA with ⟨eA, _⟩; induction eA using Sym2.ind with | _ _ _ => rfl

private lemma isSubdivEdgeA_inv_inr {p q : ℕ} (eB : {e : Sym2 (Fin q) // ¬ e.IsDiag}) :
    isSubdivEdgeA ((intraPartSubdivEquiv p q).symm (.inr eB)).1 = false := by
  rcases eB with ⟨eB, _⟩; induction eB using Sym2.ind with | _ _ _ => rfl

/-- Total vertex count of `BipartiteSubdividedVert p q` in terms of $p$ and $q$. -/
theorem card_bipartiteSubdividedVert_eq (p q : ℕ) :
    Fintype.card (BipartiteSubdividedVert p q) = p + q + p.choose 2 + q.choose 2 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_congr (intraPartSubdivEquiv p q), Fintype.card_sum,
    Sym2.card_subtype_not_diag, Sym2.card_subtype_not_diag, Fintype.card_fin, Fintype.card_fin]
  omega

/-- When $p + q = t$, the graph $B_t^{(p,q)}$ has $t + \binom{p}{2} + \binom{q}{2}$ vertices. -/
theorem card_bipartiteSubdividedVert {p q t : ℕ} (ht : p + q = t) :
    Fintype.card (BipartiteSubdividedVert p q) = t + p.choose 2 + q.choose 2 := by
  rw [card_bipartiteSubdividedVert_eq, ht]

/-- Whenever $2 \le p + q$, the vertex type `BipartiteSubdividedVert p q` is nontrivial. -/
theorem nontrivial_bipartiteSubdividedVert {p q : ℕ} (hpq : 2 ≤ p + q) :
    Nontrivial (BipartiteSubdividedVert p q) := by
  rw [← Fintype.one_lt_card_iff_nontrivial, card_bipartiteSubdividedVert_eq]; omega

/-! #### Explicit Branch Sets, Subdivision Sets, Bipartition Parts, and `partColor` -/

/-- Proper 2-coloring map of $B_t^{(p,q)}$, evaluating to `true` on $A' = A \cup S_B$ and `false`
on $B' = B \cup S_A$. -/
def partColor (p q : ℕ) : BipartiteSubdividedVert p q → Bool
  | .inl v => v.isLeft
  | .inr e => !isSubdivEdgeA e.1

@[simp, grind =] theorem partColor_inl (p q : ℕ) (v : Fin p ⊕ Fin q) :
    partColor p q (.inl v) = v.isLeft := by rfl
@[simp, grind =] theorem partColor_inr (p q : ℕ) (e : IntraPartSubdivEdge p q) :
    partColor p q (.inr e) = !isSubdivEdgeA e.1 := by rfl

/-- Across every edge of `bipartiteSubdividedClique p q`, `partColor p q` flips sign. -/
theorem partColor_adj_eq_not {p q : ℕ} {x y : BipartiteSubdividedVert p q}
    (h : (bipartiteSubdividedClique p q).Adj x y) :
    partColor p q x = !partColor p q y := by
  rcases x with u | ⟨e, he₁, he₂⟩ <;> rcases y with v | ⟨e', he'₁, he'₂⟩
  · rw [bipartiteSubdividedClique_adj_inl_inl] at h; simp only [partColor_inl]
    cases hu : u.isLeft <;> cases hv : v.isLeft <;> simp [hu, hv] at h ⊢
  · rw [bipartiteSubdividedClique_adj_inl_inr] at h
    induction e' using Sym2.ind with
    | _ z w =>
      rw [mem_intraPartEdgeSet_mk] at he'₂; rw [Sym2.mem_iff] at h
      simp only [partColor_inl, partColor_inr, isSubdivEdgeA_mk, Bool.not_not]
      rcases h with rfl | rfl <;> simp [← he'₂]
  · rw [bipartiteSubdividedClique_adj_inr_inl] at h
    induction e using Sym2.ind with
    | _ z w =>
      rw [mem_intraPartEdgeSet_mk] at he₂; rw [Sym2.mem_iff] at h
      simp only [partColor_inr, partColor_inl, isSubdivEdgeA_mk]
      rcases h with rfl | rfl <;> simp [← he₂]
  · exact False.elim (bipartiteSubdividedClique_adj_inr_inr.mp h)

/-- Proper `Bool`-coloring of `bipartiteSubdividedClique p q` induced by `partColor p q`. -/
def bipartiteSubdividedCliqueColoring (p q : ℕ) :
    (bipartiteSubdividedClique p q).Coloring Bool :=
  Coloring.mk (partColor p q) fun h ↦ by
    rw [partColor_adj_eq_not h]; cases partColor p q _ <;> decide

@[simp, grind =] theorem bipartiteSubdividedCliqueColoring_apply (p q : ℕ)
    (x : BipartiteSubdividedVert p q) :
    bipartiteSubdividedCliqueColoring p q x = partColor p q x := by rfl

/-- Left branch vertex set $A \subseteq V(B_t^{(p,q)})$ corresponding to `Fin p`. -/
def branchSetA (p q : ℕ) : Set (BipartiteSubdividedVert p q) :=
  Set.range fun a : Fin p ↦ .inl (.inl a)
/-- Right branch vertex set $B \subseteq V(B_t^{(p,q)})$ corresponding to `Fin q`. -/
def branchSetB (p q : ℕ) : Set (BipartiteSubdividedVert p q) :=
  Set.range fun b : Fin q ↦ .inl (.inr b)
/-- Full branch vertex set $A \cup B \subseteq V(B_t^{(p,q)})$. -/
def branchSet (p q : ℕ) : Set (BipartiteSubdividedVert p q) := Set.range Sum.inl
/-- Subdivision vertex set $S_A$ on edges with both endpoints in $A$. -/
def subdivSetA (p q : ℕ) : Set (BipartiteSubdividedVert p q) :=
  {x | ∃ e, x = .inr e ∧ isSubdivEdgeA e.1 = true}
/-- Subdivision vertex set $S_B$ on edges with both endpoints in $B$. -/
def subdivSetB (p q : ℕ) : Set (BipartiteSubdividedVert p q) :=
  {x | ∃ e, x = .inr e ∧ isSubdivEdgeA e.1 = false}
/-- Left part $A' = A \cup S_B$ of the canonical bipartition of $B_t^{(p,q)}$. -/
def partLeft (p q : ℕ) : Set (BipartiteSubdividedVert p q) := branchSetA p q ∪ subdivSetB p q
/-- Right part $B' = B \cup S_A$ of the canonical bipartition of $B_t^{(p,q)}$. -/
def partRight (p q : ℕ) : Set (BipartiteSubdividedVert p q) := branchSetB p q ∪ subdivSetA p q

/-- Finset counterpart of `branchSetA p q`. -/
def branchFinsetA (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  Finset.univ.map ⟨fun a : Fin p ↦ .inl (.inl a), fun _ _ h ↦ by injection h with h'; injection h'⟩
/-- Finset counterpart of `branchSetB p q`. -/
def branchFinsetB (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  Finset.univ.map ⟨fun b : Fin q ↦ .inl (.inr b), fun _ _ h ↦ by injection h with h'; injection h'⟩
/-- Finset counterpart of `branchSet p q`. -/
def branchFinset (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
/-- Finset counterpart of `subdivSetA p q`. -/
def subdivFinsetA (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  Finset.univ.map
    ⟨fun e : {e : Sym2 (Fin p) // ¬ e.IsDiag} ↦ .inr ((intraPartSubdivEquiv p q).symm (.inl e)),
     fun _ _ h ↦ by
      injection h with h'; exact Sum.inl_injective ((intraPartSubdivEquiv p q).symm.injective h')⟩
/-- Finset counterpart of `subdivSetB p q`. -/
def subdivFinsetB (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  Finset.univ.map
    ⟨fun e : {e : Sym2 (Fin q) // ¬ e.IsDiag} ↦ .inr ((intraPartSubdivEquiv p q).symm (.inr e)),
     fun _ _ h ↦ by
      injection h with h'; exact Sum.inr_injective ((intraPartSubdivEquiv p q).symm.injective h')⟩
/-- Finset counterpart of `partLeft p q`. -/
def partLeftFinset (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  branchFinsetA p q ∪ subdivFinsetB p q
/-- Finset counterpart of `partRight p q`. -/
def partRightFinset (p q : ℕ) : Finset (BipartiteSubdividedVert p q) :=
  branchFinsetB p q ∪ subdivFinsetA p q

@[simp, grind =] theorem mem_branchSet_iff {p q : ℕ} {x : BipartiteSubdividedVert p q} :
    x ∈ branchSet p q ↔ x.isLeft = true := by rcases x with v | e <;> simp [branchSet]

theorem branchSet_eq_union (p q : ℕ) : branchSet p q = branchSetA p q ∪ branchSetB p q := by
  ext x; rcases x with (a | b) | e <;> simp [branchSet, branchSetA, branchSetB]

theorem disjoint_branchSetA_branchSetB (p q : ℕ) : Disjoint (branchSetA p q) (branchSetB p q) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb

theorem mem_branchSetA_iff_mem_branchSet_and_partColor {p q : ℕ}
    {x : BipartiteSubdividedVert p q} :
    x ∈ branchSetA p q ↔ x ∈ branchSet p q ∧ partColor p q x = true := by
  rcases x with (a | b) | e <;> simp [branchSetA]

theorem mem_branchSetB_iff_mem_branchSet_and_partColor {p q : ℕ}
    {x : BipartiteSubdividedVert p q} :
    x ∈ branchSetB p q ↔ x ∈ branchSet p q ∧ partColor p q x = false := by
  rcases x with (a | b) | e <;> simp [branchSetB]

/-- Membership in `partLeft p q` holds iff `partColor p q` evaluates to `true`. -/
@[simp, grind =] theorem mem_partLeft_iff {p q : ℕ} {x : BipartiteSubdividedVert p q} :
    x ∈ partLeft p q ↔ partColor p q x = true := by
  rcases x with (a | b) | e
  · simp [partLeft, branchSetA]
  · simp [partLeft, branchSetA, subdivSetB]
  · simp only [partLeft, Set.mem_union, branchSetA, Set.mem_range, reduceCtorEq, exists_false,
      false_or, subdivSetB, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_left', partColor_inr,
      Bool.not_eq_true']

/-- Membership in `partRight p q` holds iff `partColor p q` evaluates to `false`. -/
@[simp, grind =] theorem mem_partRight_iff {p q : ℕ} {x : BipartiteSubdividedVert p q} :
    x ∈ partRight p q ↔ partColor p q x = false := by
  rcases x with (a | b) | e
  · simp [partRight, branchSetB, subdivSetA]
  · simp [partRight, branchSetB]
  · simp only [partRight, Set.mem_union, branchSetB, Set.mem_range, reduceCtorEq, exists_false,
      false_or, subdivSetA, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_left', partColor_inr,
      Bool.not_eq_false']

@[simp] theorem coe_branchFinsetA (p q : ℕ) :
    (branchFinsetA p q : Set (BipartiteSubdividedVert p q)) = branchSetA p q := by
  ext x; simp only [branchFinsetA, Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl
@[simp] theorem coe_branchFinsetB (p q : ℕ) :
    (branchFinsetB p q : Set (BipartiteSubdividedVert p q)) = branchSetB p q := by
  ext x; simp only [branchFinsetB, Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl
@[simp] theorem coe_branchFinset (p q : ℕ) :
    (branchFinset p q : Set (BipartiteSubdividedVert p q)) = branchSet p q := by
  ext x; simp only [branchFinset, Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl
@[simp] theorem coe_subdivFinsetA (p q : ℕ) :
    (subdivFinsetA p q : Set (BipartiteSubdividedVert p q)) = subdivSetA p q := by
  ext x; simp only [subdivFinsetA, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
    subdivSetA, Set.mem_ofPred_eq]
  refine ⟨fun ⟨eA, hx⟩ ↦ hx ▸ ⟨_, rfl, isSubdivEdgeA_inv_inl eA⟩, fun ⟨e, hx, he⟩ ↦ ?_⟩
  subst hx; rcases h : intraPartSubdivEquiv p q e with eA | eB
  · exact ⟨eA, congrArg Sum.inr ((intraPartSubdivEquiv p q).symm_apply_eq.mpr h.symm)⟩
  · have hf := isSubdivEdgeA_inv_inr (p := p) eB
    rw [← h, Equiv.symm_apply_apply] at hf; simp [he] at hf
@[simp] theorem coe_subdivFinsetB (p q : ℕ) :
    (subdivFinsetB p q : Set (BipartiteSubdividedVert p q)) = subdivSetB p q := by
  ext x; simp only [subdivFinsetB, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
    subdivSetB, Set.mem_ofPred_eq]
  refine ⟨fun ⟨eB, hx⟩ ↦ hx ▸ ⟨_, rfl, isSubdivEdgeA_inv_inr eB⟩, fun ⟨e, hx, he⟩ ↦ ?_⟩
  subst hx; rcases h : intraPartSubdivEquiv p q e with eA | eB
  · have ht := isSubdivEdgeA_inv_inl (q := q) eA
    rw [← h, Equiv.symm_apply_apply] at ht; simp [he] at ht
  · exact ⟨eB, congrArg Sum.inr ((intraPartSubdivEquiv p q).symm_apply_eq.mpr h.symm)⟩
@[simp] theorem coe_partLeftFinset (p q : ℕ) :
    (partLeftFinset p q : Set (BipartiteSubdividedVert p q)) = partLeft p q := by
  rw [partLeftFinset, Finset.coe_union, coe_branchFinsetA, coe_subdivFinsetB, partLeft]
@[simp] theorem coe_partRightFinset (p q : ℕ) :
    (partRightFinset p q : Set (BipartiteSubdividedVert p q)) = partRight p q := by
  rw [partRightFinset, Finset.coe_union, coe_branchFinsetB, coe_subdivFinsetA, partRight]

@[simp] theorem card_branchFinsetA (p q : ℕ) : #(branchFinsetA p q) = p := by simp [branchFinsetA]
@[simp] theorem card_branchFinsetB (p q : ℕ) : #(branchFinsetB p q) = q := by simp [branchFinsetB]
@[simp] theorem card_branchFinset (p q : ℕ) : #(branchFinset p q) = p + q := by simp [branchFinset]
@[simp] theorem card_subdivFinsetA (p q : ℕ) : #(subdivFinsetA p q) = p.choose 2 := by
  rw [subdivFinsetA, Finset.card_map, Finset.card_univ, Sym2.card_subtype_not_diag,
    Fintype.card_fin]
@[simp] theorem card_subdivFinsetB (p q : ℕ) : #(subdivFinsetB p q) = q.choose 2 := by
  rw [subdivFinsetB, Finset.card_map, Finset.card_univ, Sym2.card_subtype_not_diag,
    Fintype.card_fin]
@[simp] theorem ncard_branchSetA (p q : ℕ) : (branchSetA p q).ncard = p := by
  rw [← coe_branchFinsetA, Set.ncard_coe_finset, card_branchFinsetA]
@[simp] theorem ncard_branchSetB (p q : ℕ) : (branchSetB p q).ncard = q := by
  rw [← coe_branchFinsetB, Set.ncard_coe_finset, card_branchFinsetB]
@[simp] theorem ncard_branchSet (p q : ℕ) : (branchSet p q).ncard = p + q := by
  rw [← coe_branchFinset, Set.ncard_coe_finset, card_branchFinset]
@[simp] theorem ncard_subdivSetA (p q : ℕ) : (subdivSetA p q).ncard = p.choose 2 := by
  rw [← coe_subdivFinsetA, Set.ncard_coe_finset, card_subdivFinsetA]
@[simp] theorem ncard_subdivSetB (p q : ℕ) : (subdivSetB p q).ncard = q.choose 2 := by
  rw [← coe_subdivFinsetB, Set.ncard_coe_finset, card_subdivFinsetB]

private lemma disjoint_branchFinsetA_subdivFinsetB (p q : ℕ) :
    Disjoint (branchFinsetA p q) (subdivFinsetB p q) := by
  rw [← Finset.disjoint_coe, coe_branchFinsetA, coe_subdivFinsetB, Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨e, he, _⟩; exact Sum.inl_ne_inr he

private lemma disjoint_branchFinsetB_subdivFinsetA (p q : ℕ) :
    Disjoint (branchFinsetB p q) (subdivFinsetA p q) := by
  rw [← Finset.disjoint_coe, coe_branchFinsetB, coe_subdivFinsetA, Set.disjoint_left]
  rintro _ ⟨b, rfl⟩ ⟨e, he, _⟩; exact Sum.inl_ne_inr he

@[simp] theorem card_partLeftFinset (p q : ℕ) : #(partLeftFinset p q) = p + q.choose 2 := by
  rw [partLeftFinset, Finset.card_union_of_disjoint (disjoint_branchFinsetA_subdivFinsetB p q),
    card_branchFinsetA, card_subdivFinsetB]
@[simp] theorem card_partRightFinset (p q : ℕ) : #(partRightFinset p q) = q + p.choose 2 := by
  rw [partRightFinset, Finset.card_union_of_disjoint (disjoint_branchFinsetB_subdivFinsetA p q),
    card_branchFinsetB, card_subdivFinsetA]

/-- Exact part cardinality $|A'| = p + \binom{q}{2}$ for $B_t^{(p,q)}$. -/
@[simp] theorem ncard_partLeft (p q : ℕ) : (partLeft p q).ncard = p + q.choose 2 := by
  rw [← coe_partLeftFinset, Set.ncard_coe_finset, card_partLeftFinset]
/-- Exact part cardinality $|B'| = q + \binom{p}{2}$ for $B_t^{(p,q)}$. -/
@[simp] theorem ncard_partRight (p q : ℕ) : (partRight p q).ncard = q + p.choose 2 := by
  rw [← coe_partRightFinset, Set.ncard_coe_finset, card_partRightFinset]

/-- The parts `partLeft p q` and `partRight p q` are disjoint. -/
theorem disjoint_partLeft_partRight (p q : ℕ) : Disjoint (partLeft p q) (partRight p q) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_partLeft_iff] at hx₁; rw [mem_partRight_iff] at hx₂; simp [hx₁] at hx₂

/-- The parts `partLeft p q` and `partRight p q` cover `BipartiteSubdividedVert p q`. -/
theorem partLeft_union_partRight (p q : ℕ) : partLeft p q ∪ partRight p q = Set.univ := by
  ext x; simp only [Set.mem_union, mem_partLeft_iff, mem_partRight_iff, Set.mem_univ, iff_true]
  cases partColor p q x <;> simp

/-- Explicit bipartition `(partLeft p q, partRight p q)` of `bipartiteSubdividedClique p q`. -/
theorem isBipartiteWith_bipartiteSubdividedClique (p q : ℕ) :
    (bipartiteSubdividedClique p q).IsBipartiteWith (partLeft p q) (partRight p q) where
  disjoint := disjoint_partLeft_partRight p q
  mem_of_adj x y h := by
    have hc := partColor_adj_eq_not h; simp only [mem_partLeft_iff, mem_partRight_iff]
    cases hcy : partColor p q y <;> simp_all

/-- The graph `bipartiteSubdividedClique p q` is bipartite for all $p, q \in \mathbb{N}$. -/
theorem isBipartite_bipartiteSubdividedClique (p q : ℕ) :
    (bipartiteSubdividedClique p q).IsBipartite :=
  (isBipartiteWith_bipartiteSubdividedClique p q).isBipartite

/-! #### Degrees, Maximum Degree, Edge Count, Connectedness, and Clique Immersion Number -/

/-- Every branch vertex `.inl v` in `bipartiteSubdividedClique p q` has degree $p + q - 1$. -/
theorem degree_bipartiteSubdividedClique_inl_eq (p q : ℕ) (v : Fin p ⊕ Fin q) :
    (bipartiteSubdividedClique p q).degree (.inl v) = p + q - 1 := by
  refine (degree_subdivideEdgeSet_inl
    (⊤ : SimpleGraph (Fin p ⊕ Fin q)) (intraPartEdgeSet p q) v).trans ?_
  have hset : (⊤ : SimpleGraph (Fin p ⊕ Fin q)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- When $p + q = t$, every branch vertex `.inl v` in $B_t^{(p,q)}$ has degree $t - 1$. -/
theorem degree_bipartiteSubdividedClique_inl {p q t : ℕ} (ht : p + q = t) (v : Fin p ⊕ Fin q) :
    (bipartiteSubdividedClique p q).degree (.inl v) = t - 1 := by
  rw [degree_bipartiteSubdividedClique_inl_eq, ht]

/-- Every subdivision vertex `.inr e` in `bipartiteSubdividedClique p q` has degree $2$. -/
theorem degree_bipartiteSubdividedClique_inr (p q : ℕ) (e : IntraPartSubdivEdge p q) :
    (bipartiteSubdividedClique p q).degree (.inr e) = 2 := degree_subdivideEdgeSet_inr _ _ e

/-- Every vertex in `branchSet p q` has degree $t - 1$ when $p + q = t$. -/
theorem degree_eq_of_mem_branchSet {p q t : ℕ} (ht : p + q = t)
    {x : BipartiteSubdividedVert p q} (hx : x ∈ branchSet p q) :
    (bipartiteSubdividedClique p q).degree x = t - 1 := by
  rcases x with v | e
  · exact degree_bipartiteSubdividedClique_inl ht v
  · simp at hx

/-- Every vertex outside `branchSet p q` is a subdivision vertex and therefore has degree $2$. -/
theorem degree_eq_two_of_not_mem_branchSet {p q : ℕ} {x : BipartiteSubdividedVert p q}
    (hx : x ∉ branchSet p q) : (bipartiteSubdividedClique p q).degree x = 2 := by
  rcases x with v | e
  · simp at hx
  · exact degree_bipartiteSubdividedClique_inr p q e

/-- When $p + q = t$ and $4 \le t$, a vertex of $B_t^{(p,q)}$ lies in `branchSet p q` if and only
if its degree equals $t - 1$. -/
theorem mem_branchSet_iff_degree_eq {p q t : ℕ} (ht : p + q = t) (ht4 : 4 ≤ t)
    {x : BipartiteSubdividedVert p q} :
    x ∈ branchSet p q ↔ (bipartiteSubdividedClique p q).degree x = t - 1 := by
  refine ⟨degree_eq_of_mem_branchSet ht, fun hdeg ↦ ?_⟩
  by_contra hx; rw [degree_eq_two_of_not_mem_branchSet hx] at hdeg; omega

/-- When $p + q = t$ and $3 \le t$, the maximum degree of $B_t^{(p,q)}$ is $\Delta = t - 1$. -/
theorem maxDegree_bipartiteSubdividedClique {p q t : ℕ} (ht : p + q = t) (ht3 : 3 ≤ t) :
    (bipartiteSubdividedClique p q).maxDegree = t - 1 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ (t - 1) fun x ↦ ?_) ?_
  · rcases x with v | e
    · exact (degree_bipartiteSubdividedClique_inl ht v).le
    · rw [degree_bipartiteSubdividedClique_inr]; omega
  · have hne : Nonempty (Fin p ⊕ Fin q) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact ⟨.inr ⟨0, by omega⟩⟩
      · exact ⟨.inl ⟨0, hp⟩⟩
    obtain ⟨v₀⟩ := hne
    rw [← degree_bipartiteSubdividedClique_inl ht v₀]
    exact (bipartiteSubdividedClique p q).degree_le_maxDegree (.inl v₀)

/-- Exact edge count $|E(B_t^{(p,q)})| = pq + 2\binom{p}{2} + 2\binom{q}{2}$. -/
theorem card_edgeFinset_bipartiteSubdividedClique (p q : ℕ) :
    #(bipartiteSubdividedClique p q).edgeFinset = p * q + 2 * p.choose 2 + 2 * q.choose 2 := by
  have hbip : (bipartiteSubdividedClique p q).IsBipartiteWith
      (partLeftFinset p q : Set _) (partRightFinset p q : Set _) := by
    rw [coe_partLeftFinset, coe_partRightFinset]
    exact isBipartiteWith_bipartiteSubdividedClique p q
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip, partLeftFinset,
    Finset.sum_union (disjoint_branchFinsetA_subdivFinsetB p q)]
  have hsumA : ∑ v ∈ branchFinsetA p q, (bipartiteSubdividedClique p q).degree v =
      p * (p + q - 1) := by
    rw [Finset.sum_congr rfl fun v hv ↦
      degree_eq_of_mem_branchSet rfl
        ((branchSet_eq_union p q).symm ▸ Or.inl ((coe_branchFinsetA p q) ▸ (hv : v ∈ (_ : Set _))))]
    simp
  have hsumB : ∑ v ∈ subdivFinsetB p q, (bipartiteSubdividedClique p q).degree v =
      2 * q.choose 2 := by
    rw [Finset.sum_congr rfl fun v hv ↦ degree_eq_two_of_not_mem_branchSet fun hbr ↦ by
      have hv' : v ∈ subdivSetB p q := (coe_subdivFinsetB p q) ▸ (hv : v ∈ (_ : Set _))
      rcases v with u | e
      · rcases hv' with ⟨_, he, _⟩; exact Sum.inl_ne_inr he
      · simp at hbr]
    simp [Nat.mul_comm]
  have hp2 : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self p))]
  rw [hsumA, hsumB]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [show p + q - 1 = q + (p - 1) by omega, Nat.mul_add]; omega

/-- Whenever $1 \le p + q$, the graph `bipartiteSubdividedClique p q` is connected. -/
theorem connected_bipartiteSubdividedClique {p q : ℕ} (hpq : 1 ≤ p + q) :
    (bipartiteSubdividedClique p q).Connected := by
  have : Nonempty (Fin p ⊕ Fin q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, hp⟩⟩
  have htop : (⊤ : SimpleGraph (Fin p ⊕ Fin q)).Connected :=
    Connected.mk fun u v ↦ if h : u = v then h ▸ Reachable.refl _ else Adj.reachable h
  rw [bipartiteSubdividedClique_def]; exact connected_subdivideEdgeSet htop

/-- Connectedness of $B_t^{(p,q)}$ under $p + q = t$ and $3 \le t$. -/
theorem connected_bipartiteSubdividedClique_of_eq {p q t : ℕ} (ht : p + q = t) (ht3 : 3 ≤ t) :
    (bipartiteSubdividedClique p q).Connected := connected_bipartiteSubdividedClique (by omega)

/-- When $p + q = t$, the graph $B_t^{(p,q)}$ contains an explicit strong $K_t$-immersion with the
branch vertices `Fin p ⊕ Fin q` as terminals. -/
theorem hasStrongCliqueImmersion_bipartiteSubdividedClique {p q t : ℕ} (ht : p + q = t) :
    (bipartiteSubdividedClique p q).HasStrongCliqueImmersion t := by
  let e : Fin t ≃ Fin p ⊕ Fin q := (finCongr ht.symm).trans finSumFinEquiv.symm
  let φ : (⊤ : SimpleGraph (Fin t)) →g (⊤ : SimpleGraph (Fin p ⊕ Fin q)) :=
    ⟨e, fun hab ↦ e.injective.ne hab⟩
  rw [bipartiteSubdividedClique_def]
  exact ⟨Sum.inl ∘ e,
    (isStrongImmersion_subdivideEdgeSet_inl
      (⊤ : SimpleGraph (Fin p ⊕ Fin q)) (intraPartEdgeSet p q)).comapHom φ e.injective⟩

/-- When $p + q = t$, the graph $B_t^{(p,q)}$ contains a (weak) $K_t$-immersion. -/
theorem hasCliqueImmersion_bipartiteSubdividedClique {p q t : ℕ} (ht : p + q = t) :
    (bipartiteSubdividedClique p q).HasCliqueImmersion t :=
  (hasStrongCliqueImmersion_bipartiteSubdividedClique ht).hasCliqueImmersion

/-- Lower bound $\mathrm{im}(B_t^{(p,q)}) \ge t$ whenever $p + q = t$. -/
theorem le_immersionNum_bipartiteSubdividedClique {p q t : ℕ} (ht : p + q = t) :
    t ≤ immersionNum (bipartiteSubdividedClique p q) :=
  le_immersionNum_iff.mpr (hasCliqueImmersion_bipartiteSubdividedClique ht)

/-- When $p + q = t$ and $3 \le t$, the graph $B_t^{(p,q)}$ has no $K_{t+1}$-immersion because
$\Delta(B_t^{(p,q)}) = t - 1$. -/
theorem not_hasCliqueImmersion_bipartiteSubdividedClique_succ {p q t : ℕ} (ht : p + q = t)
    (ht3 : 3 ≤ t) : ¬ (bipartiteSubdividedClique p q).HasCliqueImmersion (t + 1) := by
  refine not_hasCliqueImmersion_of_maxDegree_add_one_lt ?_
  rw [maxDegree_bipartiteSubdividedClique ht ht3]; omega

/-- Upper bound $\mathrm{im}(B_t^{(p,q)}) \le t$ when $p + q = t$ and $3 \le t$. -/
theorem immersionNum_bipartiteSubdividedClique_le {p q t : ℕ} (ht : p + q = t) (ht3 : 3 ≤ t) :
    immersionNum (bipartiteSubdividedClique p q) ≤ t := by
  have := immersionNum_le_maxDegree_add_one (bipartiteSubdividedClique p q)
  rw [maxDegree_bipartiteSubdividedClique ht ht3] at this; omega

/-- Exact clique immersion number $\mathrm{im}(B_t^{(p,q)}) = t$ whenever $p + q = t$ and
$3 \le t$. -/
theorem immersionNum_bipartiteSubdividedClique {p q t : ℕ} (ht : p + q = t) (ht3 : 3 ≤ t) :
    immersionNum (bipartiteSubdividedClique p q) = t :=
  le_antisymm (immersionNum_bipartiteSubdividedClique_le ht ht3)
    (le_immersionNum_bipartiteSubdividedClique ht)

@[simp] theorem immersionNum_bipartiteSubdividedClique_eq_add {p q : ℕ} (hpq : 3 ≤ p + q) :
    immersionNum (bipartiteSubdividedClique p q) = p + q :=
  immersionNum_bipartiteSubdividedClique rfl hpq

end BipartiteSubdividedClique

end Papers.arxiv_2605_28518
