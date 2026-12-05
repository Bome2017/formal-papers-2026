module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Ultrabubbles in Bidirected Graphs

Formalization of Section 3 (`\label{s:ultrabubbles}`, `main.tex:327-499`) of `arXiv:2605.13074`:
the Paten–Sena splitting definition of ultrabubbles (`def:ultrabubble-complex`), the simplified
path-based definition (`def:ultrabubble`), component equivalence (`lem:ultrabubble-component`),
and equivalence of definitions (`thm:ultrabubble-definition-equivalence`).

## Main definitions

* `Papers.«arxiv-2605.13074».IsSeparableComplex`,
  `Papers.«arxiv-2605.13074».ultrabubbleComponentComplex`,
  `Papers.«arxiv-2605.13074».IsUltrabubbleComplex`: Paten et al. / Sena et al. definition
  (`def:ultrabubble-complex`, `main.tex:362-377`).
* `Papers.«arxiv-2605.13074».ultrabubbleComponent`,
  `Papers.«arxiv-2605.13074».IsUltrabubbleSimplifiedLiteral`,
  `Papers.«arxiv-2605.13074».IsUltrabubbleSimplified`: simplified definition (`def:ultrabubble`,
  `main.tex:392-405`), both in its literal wording and with the reachability condition ensuring
  existence of a `uα`–`v\hat{β}` path.

## Main results

* `Papers.«arxiv-2605.13074».ultrabubbleComponentComplex_eq_ultrabubbleComponent`
  (`lem:ultrabubble-component`, `main.tex:410-414`): for a finite bidirected graph, the complex
  and simplified ultrabubble components coincide.
* `Papers.«arxiv-2605.13074».isUltrabubbleComplex_iff_isUltrabubbleSimplified`
  (`thm:ultrabubble-definition-equivalence`, `main.tex:444-450`): equivalence of the complex and
  repaired simplified definitions together with component equality.
* `Papers.«arxiv-2605.13074».not_ultrabubble_equiv_literal`: connected 3-vertex counterexample
  showing that literal `def:ultrabubble` without reachability is strictly weaker than
  `def:ultrabubble-complex`.
* `Papers.«arxiv-2605.13074».ultrabubble_diamond_witness`: non-degenerate 4-vertex diamond
  ultrabubble witness.
-/

public section

namespace Papers.arxiv_2605_13074

open BidirectedGraph

section Definitions

variable {V : Type*}

/-! ### Original (splitting-based) ultrabubble definition (`def:ultrabubble-complex`) -/

/-- Condition (a) of `def:ultrabubble-complex` (`main.tex:366-368`): `ua.1 ≠ vb.1` and in the
graph created by splitting `ua` and `vb`, the connected component containing `ua.1` also contains
`vb.1` and avoids both split copies `splitU` and `splitV`. -/
@[expose] def IsSeparableComplex (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  ua.1 ≠ vb.1 ∧
  (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig vb.1) ∧
  ¬(G.splitPair ua vb).UndirReachable (.orig ua.1) .splitU ∧
  ¬(G.splitPair ua vb).UndirReachable (.orig ua.1) .splitV

/-- The ultrabubble component `B ⊆ G` of `{ua, vb}` by `def:ultrabubble-complex`
(`main.tex:367-368`): the connected component of `orig ua.1` in `G.splitPair ua vb`, projected
back to `G` (keeping edges whose endpoints avoid `ua.flip` and `vb.flip` and lie in `B`). -/
@[expose] def ultrabubbleComponentComplex (G : BidirectedGraph V) (ua vb : SignedNode V) :
    BidirectedSubgraph G where
  verts := { w : V | (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig w) }
  Edge e := G.Edge e ∧ ∃ x y : SignedNode V, e = s(x, y) ∧
    x ≠ ua.flip ∧ x ≠ vb.flip ∧ y ≠ ua.flip ∧ y ≠ vb.flip ∧
    (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig x.1) ∧
    (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig y.1)
  edge_sub _ h := h.1
  edge_mem_verts x y h := by
    obtain ⟨_, a, b, heq, -, -, -, -, ha, hb⟩ := h
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩

/-- Conditions (a)–(c) of `def:ultrabubble-complex` (separable, tipless, acyclic). -/
@[expose] def IsUltrabubbleComplexABC (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  IsSeparableComplex G ua vb ∧
  (∀ w ∈ (ultrabubbleComponentComplex G ua vb).verts,
    w ≠ ua.1 → w ≠ vb.1 → ¬(ultrabubbleComponentComplex G ua vb).toBidirectedGraph.IsTip w) ∧
  (ultrabubbleComponentComplex G ua vb).toBidirectedGraph.IsAcyclic

/-- **Definition (`def:ultrabubble-complex`, `main.tex:362-377`):** `{ua, vb}` is an ultrabubble
if it is (a) separable, (b) tipless on `V(B) \ {u, v}`, (c) acyclic (no proper cycloid in `B`),
and (d) minimal (no `wγ` with `w ∈ V(B) \ {u, v}` makes both `{ua, wγ}` and `{w\hat{γ}, vb}`
separable). -/
@[expose] def IsUltrabubbleComplex (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  IsUltrabubbleComplexABC G ua vb ∧
  ∀ (w : V) (γ : Sign), w ∈ (ultrabubbleComponentComplex G ua vb).verts →
    w ≠ ua.1 → w ≠ vb.1 →
    ¬(IsSeparableComplex G ua (w, γ) ∧ IsSeparableComplex G (w, γ.flip) vb)

/-! ### Simplified ultrabubble definition (`def:ultrabubble`) -/

/-- The simplified ultrabubble component `B` of `{ua, vb}` (`def:ultrabubble`, `main.tex:395`):
consists of `ua.1`, `vb.1`, and all nodes and edges lying on `ua`–`vb.flip` bidirected paths. -/
@[expose] def ultrabubbleComponent (G : BidirectedGraph V) (ua vb : SignedNode V) :
    BidirectedSubgraph G where
  verts := { w : V | w = ua.1 ∨ w = vb.1 ∨
    ∃ p, G.IsPath ua vb.flip p ∧ ∃ s ∈ p, s.1 = w }
  Edge e := G.Edge e ∧ ∃ p, G.IsPath ua vb.flip p ∧ e ∈ walkEdges p
  edge_sub _ h := h.1
  edge_mem_verts x y h := by
    obtain ⟨_, p, hp, he⟩ := h
    obtain ⟨a, b, hab, heq⟩ := mem_walkEdges_iff.mp he
    have ⟨ha, hb⟩ := mem_of_mem_zip_tail hab
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨p, hp, x, ha, rfl⟩),
        Or.inr (Or.inr ⟨p, hp, b, hb, rfl⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨p, hp, b, hb, rfl⟩),
        Or.inr (Or.inr ⟨p, hp, y, ha, rfl⟩)⟩

/-- Condition (a) of `def:ultrabubble` (`main.tex:398`): any signed node `x` incident to an edge
outside `B` either satisfies `x.1 ∉ V(B)` or `x = ua.flip` or `x = vb.flip`. -/
@[expose] def IsUltrabubbleSeparable (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  ∀ x y : SignedNode V, G.Edge s(x, y) → ¬(ultrabubbleComponent G ua vb).Edge s(x, y) →
    x.1 ∈ (ultrabubbleComponent G ua vb).verts → x = ua.flip ∨ x = vb.flip

/-- Condition (b) of `def:ultrabubble` (`main.tex:400`): `B` contains no proper cycloid. -/
@[expose] def IsUltrabubbleAcyclic (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  (ultrabubbleComponent G ua vb).toBidirectedGraph.IsAcyclic

/-- Literal `def:ultrabubble` (`main.tex:392-405`) without requiring existence of a
`ua`–`vb.flip` path. -/
@[expose] def IsUltrabubbleSimplifiedLiteral (G : BidirectedGraph V) (ua vb : SignedNode V) :
    Prop :=
  ua.1 ≠ vb.1 ∧
  IsUltrabubbleSeparable G ua vb ∧
  IsUltrabubbleAcyclic G ua vb ∧
  ∀ (w : V) (γ : Sign), w ∈ (ultrabubbleComponent G ua vb).verts →
    w ≠ ua.1 → w ≠ vb.1 →
    ¬(IsUltrabubbleSeparable G ua (w, γ) ∧ IsUltrabubbleAcyclic G ua (w, γ) ∧
      IsUltrabubbleSeparable G (w, γ.flip) vb ∧ IsUltrabubbleAcyclic G (w, γ.flip) vb)

/-- Repaired conditions (a)–(b) of `def:ultrabubble` (adding existence of a `ua`–`vb.flip`
path, i.e., `u` and `v` are connected inside `B`). -/
@[expose] def IsUltrabubbleSimplifiedAB (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  ua.1 ≠ vb.1 ∧
  (∃ p, G.IsPath ua vb.flip p) ∧
  IsUltrabubbleSeparable G ua vb ∧
  IsUltrabubbleAcyclic G ua vb

/-- **Definition (`def:ultrabubble`, repaired, `main.tex:392-405`):** `{ua, vb}` is an ultrabubble
iff `ua.1 ≠ vb.1`, there is a `ua`–`vb.flip` path, and `B` is (a) separable, (b) acyclic, and
(c) minimal. -/
@[expose] def IsUltrabubbleSimplified (G : BidirectedGraph V) (ua vb : SignedNode V) : Prop :=
  IsUltrabubbleSimplifiedAB G ua vb ∧
  ∀ (w : V) (γ : Sign), w ∈ (ultrabubbleComponent G ua vb).verts →
    w ≠ ua.1 → w ≠ vb.1 →
    ¬(IsUltrabubbleSimplifiedAB G ua (w, γ) ∧ IsUltrabubbleSimplifiedAB G (w, γ.flip) vb)

end Definitions

/-! ### Symmetry and basic component lemmas -/

section BasicLemmas

variable {V : Type*}

/-- Symmetry of `ultrabubbleComponent` in `{ua, vb}`. -/
theorem ultrabubbleComponent_symm (G : BidirectedGraph V) (ua vb : SignedNode V) :
    ultrabubbleComponent G ua vb = ultrabubbleComponent G vb ua := by
  ext w
  · simp only [ultrabubbleComponent, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, s, hs, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨flipReverse p, by simpa using isPath_flipReverse hp,
          s.flip, mem_flipReverse_iff.mpr (by simpa using hs), rfl⟩)
    · rintro (rfl | rfl | ⟨p, hp, s, hs, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨flipReverse p,
          by simpa using isPath_flipReverse hp,
          s.flip, mem_flipReverse_iff.mpr (by simpa using hs), rfl⟩)
  · simp only [ultrabubbleComponent]
    constructor
    · rintro ⟨he, p, hp, hpe⟩
      exact ⟨he, flipReverse p, by simpa using isPath_flipReverse hp, by
        rw [walkEdges_flipReverse, List.mem_reverse]; exact hpe⟩
    · rintro ⟨he, p, hp, hpe⟩
      exact ⟨he, flipReverse p, by simpa using isPath_flipReverse hp, by
        rw [walkEdges_flipReverse, List.mem_reverse]; exact hpe⟩

theorem isUltrabubbleSeparable_symm {G : BidirectedGraph V} {ua vb : SignedNode V}
    (h : IsUltrabubbleSeparable G ua vb) : IsUltrabubbleSeparable G vb ua := by
  intro x y hxy hnot hx
  rw [ultrabubbleComponent_symm G vb ua] at hnot hx
  rcases h x y hxy hnot hx with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem isUltrabubbleAcyclic_symm {G : BidirectedGraph V} {ua vb : SignedNode V}
    (h : IsUltrabubbleAcyclic G ua vb) : IsUltrabubbleAcyclic G vb ua := by
  simpa only [IsUltrabubbleAcyclic, ultrabubbleComponent_symm G vb ua] using h

/-- No edge on a bidirected `ua`–`vb.flip` path touches `ua.flip` or `vb.flip`. -/
theorem path_edges_avoid_flips {G : BidirectedGraph V} {ua vb : SignedNode V}
    {p : List (SignedNode V)} (hp : G.IsPath ua vb.flip p) {x y : SignedNode V}
    (hxy : s(x, y) ∈ walkEdges p) :
    x ≠ ua.flip ∧ x ≠ vb.flip ∧ y ≠ ua.flip ∧ y ≠ vb.flip := by
  -- Helper: any endpoint `z` of an edge on `p` cannot equal `ua.flip` or `vb.flip`.
  suffices hpt : ∀ z w : SignedNode V, (z, w) ∈ p.zip p.tail →
      z ≠ ua.flip ∧ z ≠ vb.flip ∧ w.flip ≠ ua.flip ∧ w.flip ≠ vb.flip by
    obtain ⟨a, b, hab, heq⟩ := mem_walkEdges_iff.mp hxy
    have ⟨h1, h2, h3, h4⟩ := hpt a b hab
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h3, h4, h1, h2⟩
  intro z w hzw
  obtain ⟨i, hi, rfl, rfl⟩ := mem_zip_tail_iff_exists_getElem.mp hzw
  have hlen_map : (p.map Prod.fst).length = p.length := List.length_map _
  have hinj := List.nodup_iff_injective_getElem.mp hp.2
  have hp0 : p[0]'(by omega) = ua := by
    have h0 : p.head? = some (p[0]'(by omega)) := by
      cases p with
      | nil => simp at hi
      | cons a r => rfl
    exact Option.some.inj (h0.symm.trans hp.1.1)
  have hplast : p[p.length - 1]'(by omega) = vb.flip := by
    have hl : p.getLast? = some (p[p.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact Option.some.inj (hl.symm.trans hp.1.2.1)
  have hfst_eq : ∀ {j k : ℕ} (hj : j < p.length) (hk : k < p.length),
      (p[j]'hj).1 = (p[k]'hk).1 → j = k := by
    intro j k hj hk hjk
    have hfin : (⟨j, hlen_map.symm ▸ hj⟩ : Fin (p.map Prod.fst).length) =
        ⟨k, hlen_map.symm ▸ hk⟩ := hinj (by simpa using hjk)
    exact Fin.mk.inj hfin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hi0 : i = 0 := hfst_eq (by omega) (by omega) (by rw [heq, hp0]; rfl)
    subst hi0
    rw [hp0] at heq
    exact SignedNode.ne_flip ua heq
  · intro heq
    have hil : i = p.length - 1 := hfst_eq (by omega) (by omega) (by rw [heq, hplast])
    omega
  · intro heq
    have hi10 : i + 1 = 0 := hfst_eq hi (by omega) (by
      have := congrArg Prod.fst heq; simpa [hp0] using this)
    omega
  · intro heq
    have hi1l : i + 1 = p.length - 1 := hfst_eq hi (by omega) (by
      have := congrArg Prod.fst heq; simpa [hplast] using this)
    have hlast_eq : p[i + 1]'hi = vb.flip := by
      have : p[i + 1]'hi = p[p.length - 1]'(by omega) := by congr 1
      rw [this, hplast]
    rw [hlast_eq, SignedNode.flip_flip] at heq
    exact SignedNode.ne_flip vb heq

/-- Every edge of `G` whose endpoints avoid `ua.flip` and `vb.flip` lifts unchanged to
`G.splitPair ua vb` on `.orig` vertices. -/
theorem splitPair_undirAdj_of_edge {G : BidirectedGraph V} {ua vb x y : SignedNode V}
    (hxy : G.Edge s(x, y)) (hx1 : x ≠ ua.flip) (hx2 : x ≠ vb.flip)
    (hy1 : y ≠ ua.flip) (hy2 : y ≠ vb.flip) :
    (G.splitPair ua vb).UndirAdj (.orig x.1) (.orig y.1) := by
  refine ⟨x.2, y.2, x, y, (.orig x.1, x.2), (.orig y.1, y.2), hxy,
    Or.inr (Or.inr ⟨hx1, hx2, rfl⟩), Or.inr (Or.inr ⟨hy1, hy2, rfl⟩), rfl⟩

/-- Any edge of `G.splitPair ua vb` incident to `.orig w` comes from an edge of `G` with an
endpoint `(w, γ)` avoiding `ua.flip` and `vb.flip`. -/
theorem exists_edge_of_splitPair_undirAdj {G : BidirectedGraph V} {ua vb : SignedNode V}
    {w : V} {z : SplitVertex V} (h : (G.splitPair ua vb).UndirAdj (.orig w) z) :
    ∃ (x y : SignedNode V) (y' : SignedNode (SplitVertex V)),
      G.Edge s(x, y) ∧ x.1 = w ∧ x ≠ ua.flip ∧ x ≠ vb.flip ∧
      SplitMap ua vb y y' ∧ y'.1 = z := by
  obtain ⟨α, β, a, b, a', b', hab, ha, hb, heq⟩ := h
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases ha with ⟨_, ha'⟩ | ⟨_, _, ha'⟩ | ⟨ha1, ha2, ha'⟩
    · rw [← h1] at ha'; cases congrArg Prod.fst ha'
    · rw [← h1] at ha'; cases congrArg Prod.fst ha'
    · have haw : a.1 = w := by
        have := congrArg Prod.fst (h1.trans ha')
        exact (SplitVertex.orig.inj this).symm
      exact ⟨a, b, b', hab, haw, ha1, ha2, hb, congrArg Prod.fst h2.symm⟩
  · rcases hb with ⟨_, hb'⟩ | ⟨_, _, hb'⟩ | ⟨hb1, hb2, hb'⟩
    · rw [← h1] at hb'; cases congrArg Prod.fst hb'
    · rw [← h1] at hb'; cases congrArg Prod.fst hb'
    · have hbw : b.1 = w := by
        have := congrArg Prod.fst (h1.trans hb')
        exact (SplitVertex.orig.inj this).symm
      exact ⟨b, a, a', by simpa [Sym2.eq_swap] using hab, hbw, hb1, hb2, ha,
        congrArg Prod.fst h2.symm⟩

/-- Every edge of `G` touching a vertex of `B = ultrabubbleComponentComplex G ua vb` on a signed
node other than `ua.flip` and `vb.flip` must belong to `B` when `{ua, vb}` is separable. -/
theorem edge_mem_complex_of_separable {G : BidirectedGraph V} {ua vb : SignedNode V}
    (hsep : IsSeparableComplex G ua vb) {x y : SignedNode V} (hxy : G.Edge s(x, y))
    (hxB : x.1 ∈ (ultrabubbleComponentComplex G ua vb).verts)
    (hx1 : x ≠ ua.flip) (hx2 : x ≠ vb.flip) :
    (ultrabubbleComponentComplex G ua vb).Edge s(x, y) := by
  obtain ⟨y', hy'⟩ := splitMap_exists ua vb y
  have hadj : (G.splitPair ua vb).UndirAdj (.orig x.1) y'.1 :=
    ⟨x.2, y'.2, x, y, (.orig x.1, x.2), y', hxy, Or.inr (Or.inr ⟨hx1, hx2, rfl⟩), hy', rfl⟩
  have hreach : (G.splitPair ua vb).UndirReachable (.orig ua.1) y'.1 :=
    hxB.tail hadj
  rcases hy' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hy1, hy2, rfl⟩
  · exact absurd hreach hsep.2.2.1
  · exact absurd hreach hsep.2.2.2
  · exact ⟨hxy, x, y, rfl, hx1, hx2, hy1, hy2, hxB, hreach⟩

/-- In a complex-separable pair, `u` has no incident edge in `B` at `ua.flip` and `v` has none
at `vb.flip`. -/
theorem complex_edge_avoid_flips {G : BidirectedGraph V} {ua vb x y : SignedNode V}
    (h : (ultrabubbleComponentComplex G ua vb).Edge s(x, y)) :
    x ≠ ua.flip ∧ x ≠ vb.flip ∧ y ≠ ua.flip ∧ y ≠ vb.flip := by
  obtain ⟨_, a, b, heq, ha1, ha2, hb1, hb2, -, -⟩ := h
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha1, ha2, hb1, hb2⟩
  · exact ⟨hb1, hb2, ha1, ha2⟩

/-- In a complex-separable pair, every vertex in `B` has at least one incident edge in `B`
(because `u ≠ v` and `u` reaches `v` in `G.splitPair ua vb`). -/
theorem exists_incident_edge_in_complex {G : BidirectedGraph V} {ua vb : SignedNode V}
    (hsep : IsSeparableComplex G ua vb) {w : V}
    (hw : w ∈ (ultrabubbleComponentComplex G ua vb).verts) :
    ∃ (α : Sign) (y : SignedNode V),
      (ultrabubbleComponentComplex G ua vb).Edge s((w, α), y) := by
  -- Either `w ≠ ua.1` (use last step of reachability from `orig ua.1` to `orig w`),
  -- or `w = ua.1` (use first step of reachability from `orig ua.1` to `orig vb.1`).
  by_cases hwu : w = ua.1
  · subst hwu
    rcases Relation.ReflTransGen.cases_head hsep.2.1 with h | ⟨z, hadj, _⟩
    · exact absurd (SplitVertex.orig.inj h) hsep.1
    · obtain ⟨x, y, -, hxy, hxw, hx1, hx2, -, -⟩ := exists_edge_of_splitPair_undirAdj hadj
      have hmem := edge_mem_complex_of_separable hsep hxy (hxw ▸ Relation.ReflTransGen.refl) hx1 hx2
      exact ⟨x.2, y, by rcases x with ⟨x1, x2⟩; dsimp only at hxw; subst hxw; exact hmem⟩
  · rcases Relation.ReflTransGen.cases_tail hw with h | ⟨z, _, hadj⟩
    · exact absurd (SplitVertex.orig.inj h) hwu
    · have hadj' := (G.splitPair ua vb).undirAdj_symm hadj
      obtain ⟨x, y, -, hxy, hxw, hx1, hx2, -, -⟩ := exists_edge_of_splitPair_undirAdj hadj'
      have hmem := edge_mem_complex_of_separable hsep hxy (hxw ▸ hw) hx1 hx2
      exact ⟨x.2, y, by rcases x with ⟨x1, x2⟩; dsimp only at hxw; subst hxw; exact hmem⟩

/-- Helper for finite acyclic bidirected subgraphs: from any signed node `s` with `s.1 ∈ V(B)` we
can extend a bidirected walk in `B` until reaching a signed node with NO incident edge in `B`. -/
private theorem exists_maximal_walk_in_finite_acyclic [Finite V] {G : BidirectedGraph V}
    {B : BidirectedSubgraph G} (hacyc : B.toBidirectedGraph.IsAcyclic) (s : SignedNode V) :
    ∃ (t : SignedNode V) (w : List (SignedNode V)),
      B.toBidirectedGraph.IsWalk s t w ∧ ¬B.toBidirectedGraph.HasIncidentEdge t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Bounded recursion by remaining unvisited vertices `Fintype.card V - w.length`.
  suffices ∀ (k : ℕ) (t : SignedNode V) (w : List (SignedNode V)),
      B.toBidirectedGraph.IsWalk s t w → Fintype.card V + 1 - w.length ≤ k →
      ∃ (t' : SignedNode V) (w' : List (SignedNode V)),
        B.toBidirectedGraph.IsWalk s t' w' ∧ ¬B.toBidirectedGraph.HasIncidentEdge t' from
    this (Fintype.card V + 1) s [s] ⟨rfl, rfl, by simp⟩ (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro t w hw hlen
    have hp := isPath_of_isWalk_of_isAcyclic hacyc hw
    have hcard : w.length ≤ Fintype.card V := by
      have h1 : (w.map Prod.fst).length ≤ Fintype.card V := hp.2.length_le_card
      simpa using h1
    omega
  | succ k ih =>
    intro t w hw hlen
    by_cases hinc : B.toBidirectedGraph.HasIncidentEdge t
    · obtain ⟨y, hty⟩ := hinc
      let w2 : List (SignedNode V) := [t, y.flip]
      have hw2 : B.toBidirectedGraph.IsWalk t y.flip w2 := by
        refine ⟨rfl, rfl, ?_⟩
        simp only [w2, List.isChain_cons_cons, Step, SignedNode.flip_flip, List.isChain_singleton,
          and_true]
        exact hty
      have hw' : B.toBidirectedGraph.IsWalk s y.flip (w ++ w2.tail) :=
        isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw hw2
      have hlen' : (w ++ w2.tail).length = w.length + 1 := by simp [w2]
      exact ih y.flip (w ++ w2.tail) hw' (by omega)
    · exact ⟨t, w, hw, hinc⟩

private theorem splitPair_undirReachable_of_avoid_flips {G : BidirectedGraph V}
    {ua vb s t : SignedNode V} {w : List (SignedNode V)} (hw : G.IsWalk s t w)
    (hav : ∀ a b, (a, b) ∈ w.zip w.tail →
      a ≠ ua.flip ∧ a ≠ vb.flip ∧ b.flip ≠ ua.flip ∧ b.flip ≠ vb.flip) :
    (G.splitPair ua vb).UndirReachable (.orig s.1) (.orig t.1) := by
  induction w using List.reverseRecOn generalizing t with
  | nil => simp [IsWalk] at hw
  | append_singleton l' x ih =>
    have hxt : x = t := Option.some.inj (by simpa using hw.2.1)
    subst hxt
    cases l' with
    | nil =>
      have hxs : x = s := Option.some.inj (by simpa using hw.1)
      subst hxs; exact .refl
    | cons a r =>
      obtain ⟨y, hy_last⟩ : ∃ y, (a :: r).getLast? = some y :=
        Option.ne_none_iff_exists'.mp (by simp [List.getLast?_eq_none_iff])
      have hpre : G.IsWalk s y (a :: r) := by
        refine ⟨?_, hy_last, (List.isChain_append.mp hw.2.2).1⟩
        have h1 := hw.1
        rw [List.head?_append_of_ne_nil _ (List.cons_ne_nil a r)] at h1
        exact h1
      have hlast_pair : (y, x) ∈ (a :: r ++ [x]).zip (a :: r ++ [x]).tail := by
        refine mem_zip_tail_iff_exists_getElem.mpr ⟨r.length, by simp, ?_, ?_⟩
        · rw [List.getElem_append_left (by simp)]
          have hgl : (a :: r).getLast? = some ((a :: r)[r.length]'(by simp)) := by
            rw [List.getLast?_eq_getElem?, List.length_cons]
            simp only [Nat.add_sub_cancel]
            rw [List.getElem?_eq_getElem (by simp)]
          exact Option.some.inj (hgl.symm.trans hy_last)
        · rw [List.getElem_append_right (by simp)]; simp
      have hry : (G.splitPair ua vb).UndirReachable (.orig s.1) (.orig y.1) := by
        refine ih hpre fun c d hcd => hav c d ?_
        obtain ⟨j, hj, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hcd
        simp only [List.length_cons] at hj
        refine mem_zip_tail_iff_exists_getElem.mpr ⟨j, by simp; omega, ?_, ?_⟩
        · rw [List.getElem_append_left (by simp; omega)]; exact h1
        · rw [List.getElem_append_left (by simp; omega)]; exact h2
      have hstep : G.Edge s(y, x.flip) :=
        (Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) (y, x) hlast_pair
      have ⟨hy1, hy2, hx1, hx2⟩ := hav y x hlast_pair
      exact hry.tail (by simpa using splitPair_undirAdj_of_edge hstep hy1 hy2 hx1 hx2)

/-- Every `ua`–`vb.flip` bidirected path in `G` stays inside
`ultrabubbleComponentComplex G ua vb`. -/
theorem path_mem_complex {G : BidirectedGraph V} {ua vb : SignedNode V}
    {p : List (SignedNode V)} (hp : G.IsPath ua vb.flip p) :
    (∀ s ∈ p, s.1 ∈ (ultrabubbleComponentComplex G ua vb).verts) ∧
    (∀ e ∈ walkEdges p, (ultrabubbleComponentComplex G ua vb).Edge e) := by
  have hv : ∀ s ∈ p, s.1 ∈ (ultrabubbleComponentComplex G ua vb).verts := by
    intro s hs
    obtain ⟨p₁, -, h1, -, -, -, -, h1e, -⟩ := split_isDiwalk_at_mem (G := G.double) hp.1 hs
    exact splitPair_undirReachable_of_avoid_flips h1 fun a b hab =>
      path_edges_avoid_flips hp (mem_walkEdges_iff.mpr ⟨a, b, h1e (a, b) hab, rfl⟩)
  refine ⟨hv, ?_⟩
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := mem_walkEdges_iff.mp he
  have ⟨ha, hb⟩ := mem_of_mem_zip_tail hab
  have ⟨ha1, ha2, hb1, hb2⟩ := path_edges_avoid_flips hp he
  have hstep : G.Edge s(a, b.flip) :=
    (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.1.2.2) (a, b) hab
  exact ⟨hstep, a, b.flip, rfl, ha1, ha2, hb1, hb2, hv a ha, hv b hb⟩

/-! ### Lemma `lem:ultrabubble-component` (`main.tex:410-442`) -/

/-- Helper: under `IsUltrabubbleComplexABC G ua vb` (separable + tipless + acyclic, on a finite
node type), `ultrabubbleComponentComplex G ua vb = ultrabubbleComponent G ua vb` and a
`ua`–`vb.flip` path exists. -/
theorem ultrabubbleComponentComplex_eq_of_abc [Finite V] {G : BidirectedGraph V}
    {ua vb : SignedNode V} (habc : IsUltrabubbleComplexABC G ua vb) :
    ultrabubbleComponentComplex G ua vb = ultrabubbleComponent G ua vb ∧
      ∃ p, G.IsPath ua vb.flip p := by
  obtain ⟨hsep, htipless, hacyc⟩ := habc
  let B := ultrabubbleComponentComplex G ua vb
  -- First, any node `t` with `t.1 ∈ B.verts` and no incident edge in `B` must be `ua.flip` or
  -- `vb.flip`.
  have hdead : ∀ t : SignedNode V, t.1 ∈ B.verts → ¬B.toBidirectedGraph.HasIncidentEdge t →
      t = ua.flip ∨ t = vb.flip := by
    intro t ht hno
    by_cases htu : t.1 = ua.1
    · rcases SignedNode.eq_or_eq_flip_of_fst_eq htu with rfl | rfl
      · exfalso
        obtain ⟨α, y, hαy⟩ := exists_incident_edge_in_complex hsep ht
        have hα_ne : (ua.1, α) ≠ ua.flip := (complex_edge_avoid_flips hαy).1
        have hα_eq : α = ua.2 := by
          rcases Sign.eq_or_eq_flip ua.2 α with rfl | rfl
          · rfl
          · exact absurd rfl hα_ne
        subst hα_eq
        exact hno ⟨y, hαy⟩
      · exact Or.inl (SignedNode.flip_flip t).symm
    · by_cases htv : t.1 = vb.1
      · rcases SignedNode.eq_or_eq_flip_of_fst_eq htv with rfl | rfl
        · exfalso
          obtain ⟨α, y, hαy⟩ := exists_incident_edge_in_complex hsep ht
          have hα_ne : (vb.1, α) ≠ vb.flip := (complex_edge_avoid_flips hαy).2.1
          have hα_eq : α = vb.2 := by
            rcases Sign.eq_or_eq_flip vb.2 α with rfl | rfl
            · rfl
            · exact absurd rfl hα_ne
          subst hα_eq
          exact hno ⟨y, hαy⟩
        · exact Or.inr (SignedNode.flip_flip t).symm
      · exfalso
        obtain ⟨α, y, hαy⟩ := exists_incident_edge_in_complex hsep ht
        have hntip := htipless t.1 ht htu htv
        have hinc_t : B.toBidirectedGraph.HasIncidentEdge (t.1, α) := ⟨y, hαy⟩
        have hboth : B.toBidirectedGraph.HasIncidentEdge (t.1, .pos) ∧
            B.toBidirectedGraph.HasIncidentEdge (t.1, .neg) := by
          cases α with
          | pos =>
            refine ⟨hinc_t, ?_⟩
            by_contra hneg
            exact hntip (Or.inl ⟨hinc_t, hneg⟩)
          | neg =>
            refine ⟨?_, hinc_t⟩
            by_contra hpos
            exact hntip (Or.inr ⟨hinc_t, hpos⟩)
        rcases t with ⟨t1, t2⟩
        cases t2 with
        | pos => exact hno hboth.1
        | neg => exact hno hboth.2
  -- Walk lifting helper: any walk in `B` is a walk in `G` whose vertices stay in `B.verts`
  -- (provided its start is in `B.verts`).
  have hwalk_verts : ∀ {s t : SignedNode V} {w : List (SignedNode V)},
      B.toBidirectedGraph.IsWalk s t w → s.1 ∈ B.verts → ∀ z ∈ w, z.1 ∈ B.verts := by
    intro s t w hw hs z hz
    obtain ⟨w₁, -, h1, -, -, -, -, -, -⟩ :=
      split_isDiwalk_at_mem (G := B.toBidirectedGraph.double) hw hz
    cases w₁ with
    | nil => simp [isDiwalk_iff] at h1
    | cons a r =>
      have has : a = s := Option.some.inj h1.1
      subst a
      cases r with
      | nil =>
        have hzs : s = z := Option.some.inj (by simpa using h1.2.1)
        exact hzs ▸ hs
      | cons b r' =>
        obtain ⟨k, hk⟩ : ∃ k, (s :: b :: r').length = k + 2 := ⟨r'.length, rfl⟩
        have hpair : ((s :: b :: r')[k]'(by omega), (s :: b :: r')[k + 1]'(by omega)) ∈
            (s :: b :: r').zip (s :: b :: r').tail :=
          mem_zip_tail_iff_exists_getElem.mpr ⟨k, by omega, rfl, rfl⟩
        have hedge : B.Edge s(_, _) := (Digraph.isChain_iff_forall_mem_zip_tail.mp h1.2.2) _ hpair
        have hlast_eq : (s :: b :: r')[k + 1]'(by omega) = z := by
          have hgl : (s :: b :: r').getLast? = some ((s :: b :: r')[k + 1]'(by omega)) := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            congr 1; simp [hk]
          exact Option.some.inj (hgl.symm.trans h1.2.1)
        have hmem := (B.edge_mem_verts hedge).2
        simpa [hlast_eq] using hmem
  have hwalk_G : ∀ {s t : SignedNode V} {w : List (SignedNode V)},
      B.toBidirectedGraph.IsWalk s t w → G.IsWalk s t w := fun hw =>
    isDiwalk_mono (G := B.toBidirectedGraph.double) (H := G.double) hw
      fun _ _ h => B.edge_sub ((Digraph.isChain_iff_forall_mem_zip_tail.mp hw.2.2) _ h)
  -- Existence of a `ua`–`vb.flip` path in `B`:
  have hex_path : ∃ p, B.toBidirectedGraph.IsPath ua vb.flip p := by
    obtain ⟨t, w, hw, hno⟩ := exists_maximal_walk_in_finite_acyclic hacyc ua
    have htB : t.1 ∈ B.verts := hwalk_verts hw Relation.ReflTransGen.refl t
      (last_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hw)
    rcases hdead t htB hno with rfl | rfl
    · exfalso
      have hlen : 2 ≤ w.length := by
        cases w with
        | nil => simp [IsWalk] at hw
        | cons a r =>
          cases r with
          | nil =>
            have h1 : a = ua := Option.some.inj hw.1
            have h2 : a = ua.flip := Option.some.inj (by simpa using hw.2.1)
            exact absurd (h1.symm.trans h2) (SignedNode.ne_flip ua)
          | cons _ _ => simp
      exact hacyc ua.1 ua.2 ua.2.flip w ⟨hw, hlen⟩
    · exact ⟨w, isPath_of_isWalk_of_isAcyclic hacyc hw⟩
  -- Every vertex `x ∈ B.verts` lies on a `ua`–`vb.flip` path in `B`:
  have hver_in : ∀ x ∈ B.verts, ∃ p, B.toBidirectedGraph.IsPath ua vb.flip p ∧
      ∃ s ∈ p, s.1 = x := by
    intro x hx
    by_cases hxu : x = ua.1
    · subst hxu
      obtain ⟨p, hp⟩ := hex_path
      exact ⟨p, hp, ua, head_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hp.1, rfl⟩
    · by_cases hxv : x = vb.1
      · subst hxv
        obtain ⟨p, hp⟩ := hex_path
        exact ⟨p, hp, vb.flip, last_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hp.1, rfl⟩
      · obtain ⟨t₁, w₁, hw₁, hno₁⟩ := exists_maximal_walk_in_finite_acyclic hacyc (x, .pos)
        obtain ⟨t₂, w₂, hw₂, hno₂⟩ := exists_maximal_walk_in_finite_acyclic hacyc (x, .neg)
        have ht₁B : t₁.1 ∈ B.verts :=
          hwalk_verts hw₁ hx t₁ (last_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hw₁)
        have ht₂B : t₂.1 ∈ B.verts :=
          hwalk_verts hw₂ hx t₂ (last_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hw₂)
        rcases hdead t₁ ht₁B hno₁ with rfl | rfl <;>
        rcases hdead t₂ ht₂B hno₂ with rfl | rfl
        · -- Both `(x, +)` and `(x, -)` reach `ua.flip` => cycloid at `ua.1`!
          exfalso
          have hw₁_rev : B.toBidirectedGraph.IsWalk ua (x, .neg) (flipReverse w₁) := by
            simpa using isWalk_flipReverse hw₁
          have hcyc := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw₁_rev hw₂
          have hlen : 2 ≤ (flipReverse w₁ ++ w₂.tail).length := by
            cases w₁ with
            | nil => simp [IsWalk] at hw₁
            | cons a r =>
              cases r with
              | nil =>
                have h1 : a = (x, .pos) := Option.some.inj hw₁.1
                have h2 : a = ua.flip := Option.some.inj (by simpa using hw₁.2.1)
                exact absurd (by simpa using congrArg Prod.fst (h1.symm.trans h2)) hxu
              | cons _ _ =>
                rw [length_append_tail_of_isDiwalk (G := B.toBidirectedGraph.double) hw₂]
                have hw2_pos : 1 ≤ w₂.length := by
                  cases w₂ with
                  | nil => simp [IsWalk] at hw₂
                  | cons _ _ => simp
                simp only [flipReverse_length, List.length_cons]
                omega
          exact hacyc ua.1 ua.2 ua.2.flip _ ⟨hcyc, hlen⟩
        · -- `(x, +)` reaches `ua.flip`, `(x, -)` reaches `vb.flip`
          have hw₁_rev : B.toBidirectedGraph.IsWalk ua (x, .neg) (flipReverse w₁) := by
            simpa using isWalk_flipReverse hw₁
          have hcomb := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw₁_rev hw₂
          refine ⟨flipReverse w₁ ++ w₂.tail, isPath_of_isWalk_of_isAcyclic hacyc hcomb,
            (x, .neg), ?_, rfl⟩
          rw [mem_append_tail_of_isDiwalk (G := B.toBidirectedGraph.double) hw₁_rev hw₂]
          exact Or.inr (head_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hw₂)
        · -- `(x, +)` reaches `vb.flip`, `(x, -)` reaches `ua.flip`
          have hw₂_rev : B.toBidirectedGraph.IsWalk ua (x, .pos) (flipReverse w₂) := by
            simpa using isWalk_flipReverse hw₂
          have hcomb := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw₂_rev hw₁
          refine ⟨flipReverse w₂ ++ w₁.tail, isPath_of_isWalk_of_isAcyclic hacyc hcomb,
            (x, .pos), ?_, rfl⟩
          rw [mem_append_tail_of_isDiwalk (G := B.toBidirectedGraph.double) hw₂_rev hw₁]
          exact Or.inr (head_mem_of_isDiwalk (G := B.toBidirectedGraph.double) hw₁)
        · -- Both reach `vb.flip` => cycloid at `vb.1`!
          exfalso
          have hw₁_rev : B.toBidirectedGraph.IsWalk vb (x, .neg) (flipReverse w₁) := by
            simpa using isWalk_flipReverse hw₁
          have hcyc := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hw₁_rev hw₂
          have hlen : 2 ≤ (flipReverse w₁ ++ w₂.tail).length := by
            cases w₁ with
            | nil => simp [IsWalk] at hw₁
            | cons a r =>
              cases r with
              | nil =>
                have h1 : a = (x, .pos) := Option.some.inj hw₁.1
                have h2 : a = vb.flip := Option.some.inj (by simpa using hw₁.2.1)
                exact absurd (by simpa using congrArg Prod.fst (h1.symm.trans h2)) hxv
              | cons _ _ =>
                rw [length_append_tail_of_isDiwalk (G := B.toBidirectedGraph.double) hw₂]
                have hw2_pos : 1 ≤ w₂.length := by
                  cases w₂ with
                  | nil => simp [IsWalk] at hw₂
                  | cons _ _ => simp
                simp only [flipReverse_length, List.length_cons]
                omega
          exact hacyc vb.1 vb.2 vb.2.flip _ ⟨hcyc, hlen⟩
  -- Every edge `e = s(a, b) ∈ B.Edge` lies on a `ua`–`vb.flip` path in `B`:
  have hedge_in : ∀ e, B.Edge e → ∃ p, B.toBidirectedGraph.IsPath ua vb.flip p ∧
      e ∈ walkEdges p := by
    intro e he
    refine Sym2.ind (fun a b he => ?_) e he
    have ⟨haB, hbB⟩ := B.edge_mem_verts he
    obtain ⟨p₁, hp₁, s₁, hs₁, hfs₁⟩ := hver_in a.1 haB
    obtain ⟨p₂, hp₂, s₂, hs₂, hfs₂⟩ := hver_in b.1 hbB
    obtain ⟨p₁a, p₁b, hp₁a, hp₁b, -, -, -, -, -⟩ :=
      split_isDiwalk_at_mem (G := B.toBidirectedGraph.double) hp₁.1 hs₁
    obtain ⟨p₂a, p₂b, hp₂a, hp₂b, -, -, -, -, -⟩ :=
      split_isDiwalk_at_mem (G := B.toBidirectedGraph.double) hp₂.1 hs₂
    have hstep_ab : B.toBidirectedGraph.IsWalk a b.flip [a, b.flip] := by
      refine ⟨rfl, rfl, ?_⟩
      simp only [List.isChain_cons_cons, Step, SignedNode.flip_flip, List.isChain_singleton,
        and_true]
      exact he
    have hstep_ba : B.toBidirectedGraph.IsWalk b a.flip [b, a.flip] := by
      refine ⟨rfl, rfl, ?_⟩
      simp only [List.isChain_cons_cons, Step, SignedNode.flip_flip, List.isChain_singleton,
        and_true]
      simpa [Sym2.eq_swap] using he
    have hcases : ∀ {x y : SignedNode V}, x.1 = y.1 → x = y ∨ x = y.flip := by
      intro x y hxy
      rcases SignedNode.eq_or_eq_flip_of_fst_eq hxy with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← SignedNode.flip_flip x, ← h])
    rcases hcases hfs₁ with hs₁_eq | hs₁_eq <;>
    rcases hcases hfs₂ with hs₂_eq | hs₂_eq
    · -- `p₁` has `a`, `p₂` has `b` => cycloid `uα ⇝ a → b.flip ⇝ uα.flip`!
      subst s₁; subst s₂
      exfalso
      have hp₂a_rev : B.toBidirectedGraph.IsWalk b.flip ua.flip (flipReverse p₂a) :=
        isWalk_flipReverse (G := B.toBidirectedGraph) hp₂a
      have h1 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hp₁a hstep_ab
      have h2 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) h1 hp₂a_rev
      have hlen : 2 ≤ (p₁a ++ [a, b.flip].tail ++ (flipReverse p₂a).tail).length := by
        have hp1_pos : 1 ≤ p₁a.length := by
          cases p₁a with
          | nil => simp [isDiwalk_iff] at hp₁a
          | cons _ _ => simp
        simp only [List.tail_cons, List.length_append, List.length_singleton]
        omega
      exact hacyc ua.1 ua.2 ua.2.flip _ ⟨h2, hlen⟩
    · -- `p₁` has `a`, `p₂` has `b.flip` => `p₁a ++ [a, b.flip].tail ++ p₂b.tail`!
      subst s₁; subst s₂
      have h1 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hp₁a hstep_ab
      have h2 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) h1 hp₂b
      refine ⟨_, isPath_of_isWalk_of_isAcyclic hacyc h2,
        mem_walkEdges_iff.mpr ⟨a, b.flip, ?_, by simp⟩⟩
      rw [zip_tail_append_tail h1.2.1 hp₂b.1, zip_tail_append_tail hp₁a.2.1 hstep_ab.1]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · -- `p₁` has `a.flip`, `p₂` has `b` => `p₂a ++ [b, a.flip].tail ++ p₁b.tail`!
      subst s₁; subst s₂
      have h1 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hp₂a hstep_ba
      have h2 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) h1 hp₁b
      refine ⟨_, isPath_of_isWalk_of_isAcyclic hacyc h2, mem_walkEdges_iff.mpr ⟨b, a.flip, ?_, by
        simp [Sym2.eq_swap]⟩⟩
      rw [zip_tail_append_tail h1.2.1 hp₁b.1, zip_tail_append_tail hp₂a.2.1 hstep_ba.1]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    · -- `p₁` has `a.flip`, `p₂` has `b.flip` => cycloid `vβ ⇝ a → b.flip ⇝ vβ.flip`!
      subst s₁; subst s₂
      exfalso
      have hp₁b_rev : B.toBidirectedGraph.IsWalk vb a (flipReverse p₁b) := by
        simpa using isWalk_flipReverse (G := B.toBidirectedGraph) hp₁b
      have h1 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) hp₁b_rev hstep_ab
      have h2 := isDiwalk_append_tail (G := B.toBidirectedGraph.double) h1 hp₂b
      have hlen : 2 ≤ (flipReverse p₁b ++ [a, b.flip].tail ++ p₂b.tail).length := by
        have hp1_pos : 1 ≤ (flipReverse p₁b).length := by
          cases p₁b with
          | nil => simp [isDiwalk_iff] at hp₁b
          | cons _ _ => simp [flipReverse]
        simp only [List.tail_cons, List.length_append, List.length_singleton]
        omega
      exact hacyc vb.1 vb.2 vb.2.flip _ ⟨h2, hlen⟩
  -- Combine `⇒` and `⇐` into `B = ultrabubbleComponent G ua vb`:
  refine ⟨?_, ?_⟩
  · ext w
    · constructor
      · intro hw
        obtain ⟨p, hp, s, hs, hfs⟩ := hver_in w hw
        exact Or.inr (Or.inr ⟨p, ⟨hwalk_G hp.1, hp.2⟩, s, hs, hfs⟩)
      · rintro (rfl | rfl | ⟨p, hp, s, hs, rfl⟩)
        · exact Relation.ReflTransGen.refl
        · exact hsep.2.1
        · exact (path_mem_complex hp).1 s hs
    · constructor
      · intro he
        obtain ⟨p, hp, hpe⟩ := hedge_in w he
        exact ⟨B.edge_sub he, p, ⟨hwalk_G hp.1, hp.2⟩, hpe⟩
      · rintro ⟨_, p, hp, hpe⟩
        exact (path_mem_complex hp).2 w hpe
  · obtain ⟨p, hp⟩ := hex_path
    exact ⟨p, hwalk_G hp.1, hp.2⟩

/-- **Lemma (`lem:ultrabubble-component`, `main.tex:410-414`):** If `{ua, vb}` is an ultrabubble
by `def:ultrabubble-complex` in a finite bidirected graph `G`, then its ultrabubble component by
`def:ultrabubble-complex` equals its ultrabubble component by `def:ultrabubble`. -/
theorem ultrabubbleComponentComplex_eq_ultrabubbleComponent [Finite V] {G : BidirectedGraph V}
    {ua vb : SignedNode V} (h : IsUltrabubbleComplex G ua vb) :
    ultrabubbleComponentComplex G ua vb = ultrabubbleComponent G ua vb :=
  (ultrabubbleComponentComplex_eq_of_abc h.1).1

/-! ### Theorem `thm:ultrabubble-definition-equivalence` (`main.tex:444-499`) -/

/-- Helper: repaired simplified conditions (a)+(b)+reachability imply complex conditions
(a)+(b)+(c) AND component equality. -/
theorem isUltrabubbleComplexABC_of_simplifiedAB {G : BidirectedGraph V} {ua vb : SignedNode V}
    (h : IsUltrabubbleSimplifiedAB G ua vb) :
    IsUltrabubbleComplexABC G ua vb ∧
      ultrabubbleComponentComplex G ua vb = ultrabubbleComponent G ua vb := by
  obtain ⟨hne, ⟨p₀, hp₀⟩, hsepS, hacycS⟩ := h
  let B' := ultrabubbleComponent G ua vb
  -- Every vertex of `B'` is reachable from `orig ua.1` in `G.splitPair ua vb`.
  have hreach_in : ∀ w ∈ B'.verts,
      (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig w) := by
    intro w hw
    have hpath_reach : ∀ (p : List (SignedNode V)), G.IsPath ua vb.flip p →
        ∀ s ∈ p, (G.splitPair ua vb).UndirReachable (.orig ua.1) (.orig s.1) := by
      intro p hp s hs
      obtain ⟨p₁, -, h1, -, -, -, -, h1e, -⟩ := split_isDiwalk_at_mem (G := G.double) hp.1 hs
      exact splitPair_undirReachable_of_avoid_flips h1 fun a b hab =>
        path_edges_avoid_flips hp (mem_walkEdges_iff.mpr ⟨a, b, h1e (a, b) hab, rfl⟩)
    rcases hw with rfl | rfl | ⟨p, hp, s, hs, rfl⟩
    · exact .refl
    · exact hpath_reach p₀ hp₀ vb.flip (last_mem_of_isDiwalk (G := G.double) hp₀.1)
    · exact hpath_reach p hp s hs
  -- In `G.splitPair ua vb`, `orig '' B'.verts` is closed under `UndirAdj`!
  have hclosed : ∀ (w : V) (z : SplitVertex V), w ∈ B'.verts →
      (G.splitPair ua vb).UndirAdj (.orig w) z → ∃ w' ∈ B'.verts, z = .orig w' := by
    intro w z hw hadj
    obtain ⟨x, y, y', hxy, hxw, hx1, hx2, hy', hzy⟩ := exists_edge_of_splitPair_undirAdj hadj
    have hmemB' : B'.Edge s(x, y) := by
      by_contra hnot
      rcases hsepS x y hxy hnot (hxw ▸ hw) with h1 | h2
      · exact hx1 h1
      · exact hx2 h2
    have hyB' : y.1 ∈ B'.verts := (B'.edge_mem_verts hmemB').2
    obtain ⟨_, p, hp, hpe⟩ := hmemB'
    have ⟨_, _, hy1, hy2⟩ := path_edges_avoid_flips hp hpe
    have hy'eq : y' = (.orig y.1, y.2) :=
      splitMap_unique hy' (Or.inr (Or.inr ⟨hy1, hy2, rfl⟩))
    exact ⟨y.1, hyB', by rw [← hzy, hy'eq]⟩
  have hreach_sub : ∀ z : SplitVertex V,
      (G.splitPair ua vb).UndirReachable (.orig ua.1) z → ∃ w ∈ B'.verts, z = .orig w := by
    intro z hz
    induction hz with
    | refl => exact ⟨ua.1, Or.inl rfl, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨w, hw, hzw⟩ := ih
      subst hzw
      exact hclosed w _ hw hadj
  have hsepC : IsSeparableComplex G ua vb := by
    refine ⟨hne, hreach_in vb.1 (Or.inr (Or.inl rfl)), ?_, ?_⟩
    · intro h
      obtain ⟨_, _, hEq⟩ := hreach_sub .splitU h
      cases hEq
    · intro h
      obtain ⟨_, _, hEq⟩ := hreach_sub .splitV h
      cases hEq
  have hcomp_eq : ultrabubbleComponentComplex G ua vb = B' := by
    ext w
    · constructor
      · intro hw
        obtain ⟨w', hw', hEq⟩ := hreach_sub (.orig w) hw
        exact (SplitVertex.orig.inj hEq) ▸ hw'
      · exact hreach_in w
    · refine Sym2.ind (fun x y => ?_) w
      constructor
      · intro hxy
        have ⟨hx1, hx2, _, _⟩ := complex_edge_avoid_flips hxy
        have hxB : x.1 ∈ B'.verts := by
          have := (ultrabubbleComponentComplex G ua vb).edge_mem_verts hxy
          obtain ⟨w'', hw'', hEq''⟩ := hreach_sub (.orig x.1) this.1
          exact (SplitVertex.orig.inj hEq'') ▸ hw''
        by_contra hnot
        rcases hsepS x y hxy.1 hnot hxB with h1 | h2
        · exact hx1 h1
        · exact hx2 h2
      · intro hxy
        obtain ⟨hG, p, hp, hpe⟩ := hxy
        exact (path_mem_complex hp).2 s(x, y) hpe
  -- Tiplessness: every `w ∈ B'.verts \ {ua.1, vb.1}` is an internal vertex of a `ua`–`vb.flip` path
  have htipless : ∀ w ∈ (ultrabubbleComponentComplex G ua vb).verts,
      w ≠ ua.1 → w ≠ vb.1 →
      ¬(ultrabubbleComponentComplex G ua vb).toBidirectedGraph.IsTip w := by
    rw [hcomp_eq]
    intro w hw hwu hwv
    rcases hw with rfl | rfl | ⟨p, hp, s, hs, rfl⟩
    · exact absurd rfl hwu
    · exact absurd rfl hwv
    · obtain ⟨k, hk, hpk⟩ := List.getElem_of_mem hs
      have hk0 : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'
        have h0 : p.head? = some (p[0]'hk) := by
          cases p with
          | nil => simp at hk
          | cons _ _ => rfl
        have hsu : s = ua := hpk.symm.trans (Option.some.inj (h0.symm.trans hp.1.1))
        exact hwu (congrArg Prod.fst hsu)
      have hkl : k + 1 < p.length := by
        by_contra hkl
        have hk' : k = p.length - 1 := by omega
        have hl : p.getLast? = some (p[k]'hk) := by
          rw [List.getLast?_eq_getElem?, ← hk', List.getElem?_eq_getElem hk]
        have hsv : s = vb.flip := hpk.symm.trans (Option.some.inj (hl.symm.trans hp.1.2.1))
        exact hwv (by simpa using congrArg Prod.fst hsv)
      -- Incoming edge at `s.flip`, outgoing edge at `s`
      have hprev_pair : (p[k - 1]'(by omega), s) ∈ p.zip p.tail :=
        mem_zip_tail_iff_exists_getElem.mpr ⟨k - 1, by omega, rfl, by
          simp only [Nat.sub_add_cancel hk0]; exact hpk⟩
      have hnext_pair : (s, p[k + 1]'hkl) ∈ p.zip p.tail :=
        mem_zip_tail_iff_exists_getElem.mpr ⟨k, hkl, hpk, rfl⟩
      have he_in : B'.Edge s(s.flip, p[k - 1]'(by omega)) := by
        have hstep := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.1.2.2) _ hprev_pair
        refine ⟨by simpa [Step, Sym2.eq_swap] using hstep, p, hp,
          mem_walkEdges_iff.mpr ⟨p[k - 1]'(by omega), s, hprev_pair, by simp [Sym2.eq_swap]⟩⟩
      have he_out : B'.Edge s(s, (p[k + 1]'hkl).flip) := by
        have hstep := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.1.2.2) _ hnext_pair
        exact ⟨hstep, p, hp, mem_walkEdges_iff.mpr ⟨s, p[k + 1]'hkl, hnext_pair, rfl⟩⟩
      have hpos : B'.toBidirectedGraph.HasIncidentEdge (s.1, .pos) := by
        rcases s with ⟨s1, s2⟩
        cases s2 with
        | pos => exact ⟨_, he_out⟩
        | neg => exact ⟨_, he_in⟩
      have hneg : B'.toBidirectedGraph.HasIncidentEdge (s.1, .neg) := by
        rcases s with ⟨s1, s2⟩
        cases s2 with
        | pos => exact ⟨_, he_in⟩
        | neg => exact ⟨_, he_out⟩
      rintro (⟨_, hn⟩ | ⟨_, hp'⟩)
      · exact hn hneg
      · exact hp' hpos
  have hacycC : (ultrabubbleComponentComplex G ua vb).toBidirectedGraph.IsAcyclic := by
    rw [hcomp_eq]; exact hacycS
  exact ⟨⟨hsepC, htipless, hacycC⟩, hcomp_eq⟩

/-- **Theorem (`thm:ultrabubble-definition-equivalence`, `main.tex:444-450`):**
In a finite bidirected graph `G`, `{ua, vb}` is an ultrabubble by `def:ultrabubble-complex` iff
it is an ultrabubble by the repaired simplified definition `def:ultrabubble`, and in that case
their ultrabubble components coincide. -/
theorem isUltrabubbleComplex_iff_isUltrabubbleSimplified [Finite V] (G : BidirectedGraph V)
    (ua vb : SignedNode V) :
    IsUltrabubbleComplex G ua vb ↔ IsUltrabubbleSimplified G ua vb := by
  constructor
  · -- (⇒) Complex → Simplified
    intro ⟨habc, hminC⟩
    obtain ⟨hcomp, hexp⟩ := ultrabubbleComponentComplex_eq_of_abc habc
    have hsepS : IsUltrabubbleSeparable G ua vb := by
      intro x y hxy hnot hxB
      rw [← hcomp] at hnot hxB
      by_contra hne
      push Not at hne
      exact hnot (edge_mem_complex_of_separable habc.1 hxy hxB hne.1 hne.2)
    have hacycS : IsUltrabubbleAcyclic G ua vb := by
      simpa only [IsUltrabubbleAcyclic, ← hcomp] using habc.2.2
    refine ⟨⟨habc.1.1, hexp, hsepS, hacycS⟩, ?_⟩
    intro w γ hw hwu hwv ⟨h1, h2⟩
    have h1C := (isUltrabubbleComplexABC_of_simplifiedAB h1).1.1
    have h2C := (isUltrabubbleComplexABC_of_simplifiedAB h2).1.1
    exact hminC w γ (hcomp.symm ▸ hw) hwu hwv ⟨h1C, h2C⟩
  · -- (⇐) Simplified → Complex
    intro ⟨habS, hminS⟩
    obtain ⟨habc, hcomp⟩ := isUltrabubbleComplexABC_of_simplifiedAB habS
    refine ⟨habc, ?_⟩
    intro w γ hw hwu hwv ⟨hsep1, hsep2⟩
    -- Take a `ua`–`vb.flip` path `p` passing through `w` in `B`
    rw [hcomp] at hw
    rcases hw with rfl | rfl | ⟨p, hp, s, hs, hfs⟩
    · exact hwu rfl
    · exact hwv rfl
    · obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq, hp₁_v, hp₂_v, hp₁_e, hp₂_e⟩ :=
        split_isDiwalk_at_mem (G := G.double) hp.1 hs
      -- Determine which sign `s` has: must be `(w, γ.flip)`!
      have hs_eq : s = (w, γ.flip) := by
        rcases SignedNode.eq_or_eq_flip_of_fst_eq (x := s) (y := (w, γ)) hfs with h | h
        · -- If `s = (w, γ)`, `p₁` ends at `(w, γ)`, so its last edge hits `(w, γ.flip) ↦ .splitV`,
          -- reaching `.splitV` from `.orig ua.1` in `G.splitPair ua (w, γ)`, contradicting `hsep1`.
          exfalso
          subst h
          have hnodup1 : (p₁.map Prod.fst).Nodup := by
            have : p₁.map Prod.fst <+: p.map Prod.fst := by
              rw [hp_eq, List.map_append]; exact List.prefix_append _ _
            exact hp.2.sublist this.sublist
          have hp1_ne : p₁ ≠ [] := by intro he; simp [he, isDiwalk_iff] at hp₁
          let pre := p₁.dropLast
          let last := p₁.getLast hp1_ne
          have hp1_snoc : p₁ = pre ++ [last] := (List.dropLast_append_getLast hp1_ne).symm
          have hlast_eq : last = (w, γ) := Option.some.inj (by simpa [hp1_snoc] using hp₁.2.1)
          rw [hlast_eq] at hp1_snoc
          cases hpre_eq : pre with
          | nil =>
            rw [hpre_eq] at hp1_snoc
            have h1 : (w, γ) = ua := Option.some.inj (by simpa [hp1_snoc] using hp₁.1)
            exact hwu (congrArg Prod.fst h1)
          | cons a r =>
            rw [hpre_eq] at hp1_snoc
            obtain ⟨y, hy_last⟩ : ∃ y, (a :: r).getLast? = some y :=
              Option.ne_none_iff_exists'.mp (by simp [List.getLast?_eq_none_iff])
            have hpre_walk : G.IsWalk ua y (a :: r) := by
              refine ⟨?_, hy_last, (List.isChain_append.mp (hp1_snoc ▸ hp₁.2.2)).1⟩
              have h1 := hp₁.1
              rw [hp1_snoc, List.head?_append_of_ne_nil _ (List.cons_ne_nil a r)] at h1
              exact h1
            have hw_not_pre : ∀ z ∈ a :: r, z.1 ≠ w := by
              intro z hz hzw
              rw [hp1_snoc, List.map_append, List.map_singleton] at hnodup1
              exact (List.nodup_append.mp hnodup1).2.2 z.1
                (List.mem_map_of_mem (f := Prod.fst) hz) w (by simp) hzw
            have hreach_y : (G.splitPair ua (w, γ)).UndirReachable (.orig ua.1) (.orig y.1) := by
              refine splitPair_undirReachable_of_avoid_flips hpre_walk fun c d hcd => ?_
              have hcd1 : (c, d) ∈ p₁.zip p₁.tail := by
                obtain ⟨j, hj, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hcd
                simp only [List.length_cons] at hj
                rw [hp1_snoc]
                refine mem_zip_tail_iff_exists_getElem.mpr ⟨j, by simp; omega, ?_, ?_⟩
                · rw [List.getElem_append_left (by simp; omega)]; exact h1
                · rw [List.getElem_append_left (by simp; omega)]; exact h2
              have ⟨hcu, _, hdu, _⟩ := path_edges_avoid_flips hp
                (mem_walkEdges_iff.mpr ⟨c, d, hp₁_e _ hcd1, rfl⟩)
              have ⟨hc_mem, hd_mem⟩ := mem_of_mem_zip_tail hcd
              exact ⟨hcu,
                fun heq => hw_not_pre c hc_mem (by simpa using congrArg Prod.fst heq),
                hdu,
                fun heq => hw_not_pre d hd_mem (by simpa using congrArg Prod.fst heq)⟩
            have hlast_pair : (y, (w, γ)) ∈ p₁.zip p₁.tail := by
              rw [hp1_snoc]
              refine mem_zip_tail_iff_exists_getElem.mpr ⟨r.length, by simp, ?_, ?_⟩
              · rw [List.getElem_append_left (by simp)]
                have hgl : (a :: r).getLast? = some ((a :: r)[r.length]'(by simp)) := by
                  rw [List.getLast?_eq_getElem?, List.length_cons]
                  simp only [Nat.add_sub_cancel]
                  rw [List.getElem?_eq_getElem (by simp)]
                exact Option.some.inj (hgl.symm.trans hy_last)
              · rw [List.getElem_append_right (by simp)]; simp
            have hlast_edge : G.Edge s(y, (w, γ.flip)) :=
              (Digraph.isChain_iff_forall_mem_zip_tail.mp hp₁.2.2) _ hlast_pair
            have hy_u : y ≠ ua.flip :=
              (path_edges_avoid_flips hp (mem_walkEdges_iff.mpr ⟨_, _, hp₁_e _ hlast_pair, rfl⟩)).1
            have hy_w : y ≠ (w, γ.flip) := fun heq =>
              hw_not_pre y (last_mem_of_isDiwalk (G := G.double) hpre_walk)
                (by simpa using congrArg Prod.fst heq)
            have hadj_sv : (G.splitPair ua (w, γ)).UndirAdj (.orig y.1) .splitV :=
              ⟨y.2, γ.flip, y, (w, γ.flip), (.orig y.1, y.2), (.splitV, γ.flip),
                hlast_edge, Or.inr (Or.inr ⟨hy_u, hy_w, rfl⟩),
                Or.inr (Or.inl ⟨fun heq => hwu (by simpa using congrArg Prod.fst heq), rfl, rfl⟩),
                rfl⟩
            exact hsep1.2.2.2 (hreach_y.tail hadj_sv)
        · rw [← SignedNode.flip_flip s, ← h]; rfl
      subst hs_eq
      -- Now `p₁` is a `ua`–`(w, γ.flip)` path and `p₂` is a `(w, γ.flip)`–`vb.flip` path!
      have hpath1 : G.IsPath ua (w, γ.flip) p₁ := by
        refine ⟨hp₁, ?_⟩
        have : p₁.map Prod.fst <+: p.map Prod.fst := by
          rw [hp_eq, List.map_append]; exact List.prefix_append _ _
        exact hp.2.sublist this.sublist
      have hpath2 : G.IsPath (w, γ.flip) vb.flip p₂ := by
        refine ⟨hp₂, ?_⟩
        cases p₂ with
        | nil => simp [isDiwalk_iff] at hp₂
        | cons a r =>
          have hne_a : a = (w, γ.flip) := Option.some.inj hp₂.1
          subst hne_a
          simp only [List.tail_cons] at hp_eq
          have hnd_app : ((p₁.map Prod.fst) ++ (r.map Prod.fst)).Nodup := by
            rw [← List.map_append, ← hp_eq]; exact hp.2
          obtain ⟨_, hndr, hdisj⟩ := List.nodup_append.mp hnd_app
          have hw_mem_p1 : w ∈ p₁.map Prod.fst :=
            List.mem_map.mpr ⟨(w, γ.flip), last_mem_of_isDiwalk (G := G.double) hp₁, rfl⟩
          have hw_not_r : w ∉ r.map Prod.fst := fun hwr => hdisj w hw_mem_p1 w hwr rfl
          simpa using List.nodup_cons.mpr ⟨hw_not_r, hndr⟩
      -- Show `vb.1 ∉ B₁.verts` and `ua.1 ∉ B₂.verts`!
      let B₁ := ultrabubbleComponentComplex G ua (w, γ)
      let B₂ := ultrabubbleComponentComplex G (w, γ.flip) vb
      have hv_not_B1 : vb.1 ∉ B₁.verts := by
        intro hv1
        have hreach_sv_v : (G.splitPair ua (w, γ)).UndirReachable .splitV (.orig vb.1) := by
          cases h₂ : p₂ with
          | nil => rw [h₂] at hp₂; simp [isDiwalk_iff] at hp₂
          | cons a r =>
            rw [h₂] at hp₂ hpath2 hp₂_e
            have ha : a = (w, γ.flip) := Option.some.inj hp₂.1
            subst ha
            cases r with
            | nil =>
              have hEq : (w, γ.flip) = vb.flip := Option.some.inj (by simpa using hp₂.2.1)
              exact absurd (by simpa using congrArg Prod.fst hEq) hwv
            | cons b r' =>
              have hbr_walk : G.IsWalk b vb.flip (b :: r') :=
                ⟨rfl, by simpa using hp₂.2.1, (List.isChain_cons_cons.mp hp₂.2.2).2⟩
              have hw_not_br : ∀ z ∈ b :: r', z.1 ≠ w := by
                intro z hz hzw
                have hnd := hpath2.2
                rw [List.map_cons, List.nodup_cons] at hnd
                exact hnd.1 (List.mem_map.mpr ⟨z, hz, hzw⟩)
              have hpair0 : ((w, γ.flip), b) ∈ ((w, γ.flip) :: b :: r').zip (b :: r') :=
                List.mem_cons_self
              have hedge0 : G.Edge s((w, γ.flip), b.flip) := (List.isChain_cons_cons.mp hp₂.2.2).1
              have hb_u : b.flip ≠ ua.flip :=
                (path_edges_avoid_flips hp
                  (mem_walkEdges_iff.mpr ⟨_, _, hp₂_e _ hpair0, rfl⟩)).2.2.1
              have hb_w : b.flip ≠ (w, γ.flip) := fun heq =>
                hw_not_br b List.mem_cons_self (by simpa using congrArg Prod.fst heq)
              have hstep0 : (G.splitPair ua (w, γ)).UndirAdj .splitV (.orig b.1) :=
                ⟨γ.flip, b.2.flip, (w, γ.flip), b.flip, (.splitV, γ.flip), (.orig b.1, b.2.flip),
                  hedge0,
                  Or.inr (Or.inl ⟨fun heq => hwu (by simpa using congrArg Prod.fst heq), rfl, rfl⟩),
                  Or.inr (Or.inr ⟨hb_u, hb_w, rfl⟩), rfl⟩
              have hrest : (G.splitPair ua (w, γ)).UndirReachable (.orig b.1) (.orig vb.1) := by
                simpa using splitPair_undirReachable_of_avoid_flips (ua := ua) (vb := (w, γ))
                  hbr_walk fun c d hcd => by
                  have hcd2 : (c, d) ∈ ((w, γ.flip) :: b :: r').zip (b :: r') :=
                    List.mem_cons_of_mem _ hcd
                  have ⟨hcu, _, hdu, _⟩ := path_edges_avoid_flips hp
                    (mem_walkEdges_iff.mpr ⟨c, d, hp₂_e _ hcd2, rfl⟩)
                  have ⟨hc_mem, hd_mem⟩ := mem_of_mem_zip_tail hcd
                  exact ⟨hcu,
                    fun heq => hw_not_br c hc_mem (by simpa using congrArg Prod.fst heq),
                    hdu,
                    fun heq => hw_not_br d hd_mem (by simpa using congrArg Prod.fst heq)⟩
              exact Relation.ReflTransGen.head hstep0 hrest
        exact hsep1.2.2.2 (hv1.trans ((G.splitPair ua (w, γ)).undirReachable_symm hreach_sv_v))
      -- Symmetrically, `ua.1 ∉ B₂.verts`!
      have hu_not_B2 : ua.1 ∉ B₂.verts := by
        intro hu2
        have hreach_su_u : (G.splitPair (w, γ.flip) vb).UndirReachable .splitU (.orig ua.1) := by
          let q := flipReverse p₁
          have hq : G.IsPath (w, γ) ua.flip q := by simpa [q] using isPath_flipReverse hpath1
          have hq_edges_p : ∀ e ∈ walkEdges q, e ∈ walkEdges p := by
            intro e he
            rw [walkEdges_flipReverse, List.mem_reverse] at he
            obtain ⟨a, b, hab, rfl⟩ := mem_walkEdges_iff.mp he
            exact mem_walkEdges_iff.mpr ⟨a, b, hp₁_e _ hab, rfl⟩
          cases hq_eq : q with
          | nil => rw [hq_eq] at hq; simp [IsPath, IsWalk] at hq
          | cons a r =>
            rw [hq_eq] at hq hq_edges_p
            have ha : a = (w, γ) := Option.some.inj hq.1.1
            subst ha
            cases r with
            | nil =>
              have hEq : (w, γ) = ua.flip := Option.some.inj (by simpa using hq.1.2.1)
              exact absurd (by simpa using congrArg Prod.fst hEq) hwu
            | cons b r' =>
              have hbr_walk : G.IsWalk b ua.flip (b :: r') :=
                ⟨rfl, by simpa using hq.1.2.1, (List.isChain_cons_cons.mp hq.1.2.2).2⟩
              have hw_not_br : ∀ z ∈ b :: r', z.1 ≠ w := by
                intro z hz hzw
                have hnd := hq.2
                rw [List.map_cons, List.nodup_cons] at hnd
                exact hnd.1 (List.mem_map.mpr ⟨z, hz, hzw⟩)
              have hpair0 : ((w, γ), b) ∈ ((w, γ) :: b :: r').zip (b :: r') := List.mem_cons_self
              have hedge0 : G.Edge s((w, γ), b.flip) := (List.isChain_cons_cons.mp hq.1.2.2).1
              have hb_v : b.flip ≠ vb.flip := (path_edges_avoid_flips hp
                (hq_edges_p _ (mem_walkEdges_iff.mpr ⟨_, _, hpair0, rfl⟩))).2.2.2
              have hb_w : b.flip ≠ (w, γ) := fun heq =>
                hw_not_br b List.mem_cons_self (by simpa using congrArg Prod.fst heq)
              have hstep0 : (G.splitPair (w, γ.flip) vb).UndirAdj .splitU (.orig b.1) :=
                ⟨γ, b.2.flip, (w, γ), b.flip, (.splitU, γ), (.orig b.1, b.2.flip),
                  hedge0, Or.inl ⟨by simp, by simp⟩,
                  Or.inr (Or.inr ⟨by simpa using hb_w, hb_v, rfl⟩), rfl⟩
              have hrest :
                  (G.splitPair (w, γ.flip) vb).UndirReachable (.orig b.1) (.orig ua.1) := by
                simpa using splitPair_undirReachable_of_avoid_flips (ua := (w, γ.flip)) (vb := vb)
                  hbr_walk fun c d hcd => by
                  have hcdq : (c, d) ∈ ((w, γ) :: b :: r').zip (b :: r') :=
                    List.mem_cons_of_mem _ hcd
                  have ⟨_, hcv, _, hdv⟩ := path_edges_avoid_flips hp
                    (hq_edges_p _ (mem_walkEdges_iff.mpr ⟨c, d, hcdq, rfl⟩))
                  have ⟨hc_mem, hd_mem⟩ := mem_of_mem_zip_tail hcd
                  exact ⟨
                    fun heq => hw_not_br c hc_mem (by simpa using congrArg Prod.fst heq),
                    hcv,
                    fun heq => hw_not_br d hd_mem (by simpa using congrArg Prod.fst heq),
                    hdv⟩
              exact Relation.ReflTransGen.head hstep0 hrest
        exact hsep2.2.2.1 (hu2.trans ((G.splitPair (w, γ.flip) vb).undirReachable_symm hreach_su_u))
      -- Show `B₁ ⊆ B` and `B₂ ⊆ B` (vertices & edges)!
      let B := ultrabubbleComponentComplex G ua vb
      have hB1_sub : (∀ z ∈ B₁.verts, z ∈ B.verts) ∧ (∀ e, B₁.Edge e → B.Edge e) := by
        have hv1 : ∀ z, (G.splitPair ua (w, γ)).UndirReachable (.orig ua.1) z →
            ∃ x ∈ B.verts, z = .orig x := by
          intro z hz
          induction hz with
          | refl => exact ⟨ua.1, Relation.ReflTransGen.refl, rfl⟩
          | tail hreach hadj ih =>
            obtain ⟨x, hxB, hzx⟩ := ih
            subst hzx
            obtain ⟨a, b, b', hab, hax, ha1, ha2, hb', hzb⟩ :=
              exists_edge_of_splitPair_undirAdj hadj
            have ha_not_vb : a ≠ vb.flip := by
              intro hEq
              have : x = vb.1 := hax.symm.trans (by simpa using congrArg Prod.fst hEq)
              exact hv_not_B1 (this ▸ hreach)
            have hmemB : B.Edge s(a, b) :=
              edge_mem_complex_of_separable habc.1 hab (hax ▸ hxB) ha1 ha_not_vb
            rcases hb' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · rw [← hzb] at hadj; exact absurd (hreach.tail hadj) hsep1.2.2.1
            · rw [← hzb] at hadj; exact absurd (hreach.tail hadj) hsep1.2.2.2
            · exact ⟨b.1, (B.edge_mem_verts hmemB).2, hzb.symm⟩
        refine ⟨fun z hz => by
          obtain ⟨x, hxB, hEq⟩ := hv1 (.orig z) hz
          exact (SplitVertex.orig.inj hEq) ▸ hxB, fun e he => ?_⟩
        refine Sym2.ind (fun a b he => ?_) e he
        have ⟨ha1, _, _, _⟩ := complex_edge_avoid_flips he
        have haB1 : a.1 ∈ B₁.verts := (B₁.edge_mem_verts he).1
        have haB : a.1 ∈ B.verts := by
          obtain ⟨x, hxB, hEq⟩ := hv1 (.orig a.1) haB1
          exact (SplitVertex.orig.inj hEq) ▸ hxB
        have ha_not_vb : a ≠ vb.flip :=
          fun hEq => hv_not_B1 ((by simpa using congrArg Prod.fst hEq : a.1 = vb.1) ▸ haB1)
        exact edge_mem_complex_of_separable habc.1 he.1 haB ha1 ha_not_vb
      have hB2_sub : (∀ z ∈ B₂.verts, z ∈ B.verts) ∧ (∀ e, B₂.Edge e → B.Edge e) := by
        have hv2 : ∀ z, (G.splitPair (w, γ.flip) vb).UndirReachable (.orig w) z →
            ∃ x ∈ B.verts, z = .orig x := by
          intro z hz
          induction hz with
          | refl =>
            refine ⟨w, ?_, rfl⟩
            dsimp [B]; rw [hcomp]
            exact Or.inr (Or.inr ⟨p, hp, (w, γ.flip), hs, rfl⟩)
          | tail hreach hadj ih =>
            obtain ⟨x, hxB, hzx⟩ := ih
            subst hzx
            obtain ⟨a, b, b', hab, hax, ha1, ha2, hb', hzb⟩ :=
              exists_edge_of_splitPair_undirAdj hadj
            have ha_not_ua : a ≠ ua.flip := by
              intro hEq
              have : x = ua.1 := hax.symm.trans (by simpa using congrArg Prod.fst hEq)
              exact hu_not_B2 (this ▸ hreach)
            have hmemB : B.Edge s(a, b) :=
              edge_mem_complex_of_separable habc.1 hab (hax ▸ hxB) ha_not_ua ha2
            rcases hb' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · rw [← hzb] at hadj; exact absurd (hreach.tail hadj) hsep2.2.2.1
            · rw [← hzb] at hadj; exact absurd (hreach.tail hadj) hsep2.2.2.2
            · exact ⟨b.1, (B.edge_mem_verts hmemB).2, hzb.symm⟩
        refine ⟨fun z hz => by
          obtain ⟨x, hxB, hEq⟩ := hv2 (.orig z) hz
          exact (SplitVertex.orig.inj hEq) ▸ hxB, fun e he => ?_⟩
        refine Sym2.ind (fun a b he => ?_) e he
        have ⟨_, ha2, _, _⟩ := complex_edge_avoid_flips he
        have haB2 : a.1 ∈ B₂.verts := (B₂.edge_mem_verts he).1
        have haB : a.1 ∈ B.verts := by
          obtain ⟨x, hxB, hEq⟩ := hv2 (.orig a.1) haB2
          exact (SplitVertex.orig.inj hEq) ▸ hxB
        have ha_not_ua : a ≠ ua.flip :=
          fun hEq => hu_not_B2 ((by simpa using congrArg Prod.fst hEq : a.1 = ua.1) ▸ haB2)
        exact edge_mem_complex_of_separable habc.1 he.1 haB ha_not_ua ha2
      -- Both `B₁` and `B₂` inherit acyclicity and tiplessness from `B`!
      have habc1 : IsUltrabubbleComplexABC G ua (w, γ) := by
        refine ⟨hsep1, ?_, ?_⟩
        · intro z hz hzu hzw
          have hzv : z ≠ vb.1 := fun h => hv_not_B1 (h ▸ hz)
          have hntip := habc.2.1 z (hB1_sub.1 z hz) hzu hzv
          intro htip
          -- Any incident edge of `z` in `B` is also in `B₁` since `z ≠ ua.1, w`!
          have hlift : ∀ α : Sign, B.toBidirectedGraph.HasIncidentEdge (z, α) →
              B₁.toBidirectedGraph.HasIncidentEdge (z, α) := by
            intro α ⟨y, hy⟩
            exact ⟨y, edge_mem_complex_of_separable hsep1 hy.1 hz
              (fun h => hzu (by simpa using congrArg Prod.fst h))
              (fun h => hzw (by simpa using congrArg Prod.fst h))⟩
          rcases htip with ⟨⟨y, hy⟩, hn⟩ | ⟨⟨y, hy⟩, hn⟩
          · exact hntip (Or.inl ⟨⟨y, hB1_sub.2 _ hy⟩, fun h => hn (hlift .neg h)⟩)
          · exact hntip (Or.inr ⟨⟨y, hB1_sub.2 _ hy⟩, fun h => hn (hlift .pos h)⟩)
        · intro x α β c hc
          exact habc.2.2 x α β c
            ⟨isDiwalk_mono (G := B₁.toBidirectedGraph.double) (H := B.toBidirectedGraph.double)
              hc.1 fun a b hab =>
              hB1_sub.2 _ ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc.1.2.2) _ hab), hc.2⟩
      have habc2 : IsUltrabubbleComplexABC G (w, γ.flip) vb := by
        refine ⟨hsep2, ?_, ?_⟩
        · intro z hz hzw hzv
          have hzu : z ≠ ua.1 := fun h => hu_not_B2 (h ▸ hz)
          have hntip := habc.2.1 z (hB2_sub.1 z hz) hzu hzv
          intro htip
          have hlift : ∀ α : Sign, B.toBidirectedGraph.HasIncidentEdge (z, α) →
              B₂.toBidirectedGraph.HasIncidentEdge (z, α) := by
            intro α ⟨y, hy⟩
            exact ⟨y, edge_mem_complex_of_separable hsep2 hy.1 hz
              (fun h => hzw (by simpa using congrArg Prod.fst h))
              (fun h => hzv (by simpa using congrArg Prod.fst h))⟩
          rcases htip with ⟨⟨y, hy⟩, hn⟩ | ⟨⟨y, hy⟩, hn⟩
          · exact hntip (Or.inl ⟨⟨y, hB2_sub.2 _ hy⟩, fun h => hn (hlift .neg h)⟩)
          · exact hntip (Or.inr ⟨⟨y, hB2_sub.2 _ hy⟩, fun h => hn (hlift .pos h)⟩)
        · intro x α β c hc
          exact habc.2.2 x α β c
            ⟨isDiwalk_mono (G := B₂.toBidirectedGraph.double) (H := B.toBidirectedGraph.double)
              hc.1 fun a b hab =>
              hB2_sub.2 _ ((Digraph.isChain_iff_forall_mem_zip_tail.mp hc.1.2.2) _ hab), hc.2⟩
      -- Convert `habc1`, `habc2` to `IsUltrabubbleSimplifiedAB` via
      -- `ultrabubbleComponentComplex_eq_of_abc`:
      obtain ⟨hc1, hex1⟩ := ultrabubbleComponentComplex_eq_of_abc habc1
      obtain ⟨hc2, hex2⟩ := ultrabubbleComponentComplex_eq_of_abc habc2
      have hS1 : IsUltrabubbleSimplifiedAB G ua (w, γ) := by
        refine ⟨hsep1.1, hex1, ?_, by simpa [IsUltrabubbleAcyclic, ← hc1] using habc1.2.2⟩
        intro x y hxy hnot hx
        rw [← hc1] at hnot hx
        by_contra hne; push Not at hne
        exact hnot (edge_mem_complex_of_separable hsep1 hxy hx hne.1 hne.2)
      have hS2 : IsUltrabubbleSimplifiedAB G (w, γ.flip) vb := by
        refine ⟨hsep2.1, hex2, ?_, by simpa [IsUltrabubbleAcyclic, ← hc2] using habc2.2.2⟩
        intro x y hxy hnot hx
        rw [← hc2] at hnot hx
        by_contra hne; push Not at hne
        exact hnot (edge_mem_complex_of_separable hsep2 hxy hx hne.1 hne.2)
      exact hminS w γ (Or.inr (Or.inr ⟨p, hp, (w, γ.flip), hs, rfl⟩)) hwu hwv ⟨hS1, hS2⟩

/-! ### Case-1 discrepancy counterexample & non-degenerate intended-domain witness -/

/-- Connected 3-vertex bidirected graph `Fin 3` with edges `{0-, 2+}` and `{2-, 1+}`:
demonstrates that literal `def:ultrabubble` (without requiring a `uα`–`v\hat{β}` path) admits
`{0+, 1-}` even though `{0+, 1-}` is not separable under `def:ultrabubble-complex`. -/
@[expose] def disconnectedPairCounterexampleGraph : BidirectedGraph (Fin 3) where
  Edge e := e = s((0, .neg), (2, .pos)) ∨ e = s((2, .neg), (1, .pos))

/-- **Counterexample to literal `thm:ultrabubble-definition-equivalence`
(`main.tex:392-405,444-450`):**
In the connected 3-vertex bidirected graph with edges `{0-, 2+}` and `{2-, 1+}`, the pair
`{0+, 1-}` satisfies literal `def:ultrabubble` (vacuously, since no `0+`–`1+` path exists), yet
fails `def:ultrabubble-complex` (splitting `0+` and `1-` isolates `0` and `1` into distinct
components). -/
theorem not_ultrabubble_equiv_literal :
    IsUltrabubbleSimplifiedLiteral disconnectedPairCounterexampleGraph (0, .pos) (1, .neg) ∧
      ¬IsUltrabubbleComplex disconnectedPairCounterexampleGraph (0, .pos) (1, .neg) := by
  let G := disconnectedPairCounterexampleGraph
  have hno_path : ∀ p, ¬G.IsPath (0, .pos) (1, .pos) p := by
    intro p hp
    cases p with
    | nil => simp [IsPath, IsWalk] at hp
    | cons a r =>
      have ha : a = (0, .pos) := Option.some.inj hp.1.1
      subst ha
      cases r with
      | nil =>
        have h01 : ((0 : Fin 3), Sign.pos) = (1, Sign.pos) :=
          Option.some.inj (by simpa using hp.1.2.1)
        exact absurd (congrArg Prod.fst h01) (by decide)
      | cons b r' =>
        have hstep : G.Edge s((0, .pos), b.flip) := (List.isChain_cons_cons.mp hp.1.2.2).1
        rcases hstep with h | h <;> rw [Sym2.eq_iff] at h
        · rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
        · rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> cases h'
  have hcomp_verts : (ultrabubbleComponent G (0, .pos) (1, .neg)).verts = {0, 1} := by
    ext w
    simp only [ultrabubbleComponent, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨p, hp, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp (hno_path p)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hcomp_edges : ∀ e, ¬(ultrabubbleComponent G (0, .pos) (1, .neg)).Edge e := by
    rintro e ⟨_, p, hp, _⟩
    exact hno_path p hp
  constructor
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro x y hxy _ hxB
      rcases hxy with h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · rw [hcomp_verts] at hxB; simp at hxB
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hcomp_verts] at hxB; simp at hxB
        · exact Or.inr rfl
    · intro v α β w hw
      cases w with
      | nil => simp [IsProperCycloid, IsProperWalk, IsWalk] at hw
      | cons a r =>
        cases r with
        | nil => simp [IsProperCycloid, IsProperWalk] at hw
        | cons b r' =>
          have hstep := (List.isChain_cons_cons.mp hw.1.2.2).1
          exact hcomp_edges _ hstep
    · intro w _ hw h0 h1
      rw [hcomp_verts] at hw
      rcases hw with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1
  · intro hC
    -- In `G.splitPair (0, +) (1, -)`, `orig 0` has NO incident edges at all!
    have hno_adj : ∀ z, ¬(G.splitPair (0, .pos) (1, .neg)).UndirAdj (.orig 0) z := by
      intro z hadj
      obtain ⟨x, y, -, hxy, hx0, hx1, -, -, -⟩ := exists_edge_of_splitPair_undirAdj hadj
      rcases hxy with h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hx1 rfl
        · simp at hx0
      · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp at hx0
        · simp at hx0
    rcases Relation.ReflTransGen.cases_head hC.1.1.2.1 with h | ⟨_, hadj, _⟩
    · exact absurd (SplitVertex.orig.inj h) (by decide)
    · exact hno_adj _ hadj

/-- Non-degenerate 4-vertex diamond bidirected graph on `Fin 4`:
edges `{0+, 1-}`, `{1+, 3-}`, `{0+, 2-}`, `{2+, 3-}` (the bubble) plus external edge `{0-, 3+}`. -/
@[expose] def diamondBidirectedGraph : BidirectedGraph (Fin 4) where
  Edge e :=
    e = s((0, .pos), (1, .neg)) ∨ e = s((1, .pos), (3, .neg)) ∨
    e = s((0, .pos), (2, .neg)) ∨ e = s((2, .pos), (3, .neg)) ∨
    e = s((0, .neg), (3, .pos))

/-- **Non-degenerate intended-domain witness:** `{0+, 3-}` is a genuine minimal ultrabubble
(with 2 internal vertices `{1, 2}`, 2 parallel paths, and an external back-edge `{0-, 3+}`)
under both `def:ultrabubble-complex` and repaired `def:ultrabubble`. -/
theorem ultrabubble_diamond_witness :
    IsUltrabubbleComplex diamondBidirectedGraph (0, .pos) (3, .neg) ∧
      IsUltrabubbleSimplified diamondBidirectedGraph (0, .pos) (3, .neg) := by
  let G := diamondBidirectedGraph
  have hp1 : G.IsPath (0, .pos) (3, .pos) [(0, .pos), (1, .pos), (3, .pos)] := by
    refine ⟨⟨rfl, rfl, ?_⟩, by decide⟩
    simp [Step, G, diamondBidirectedGraph]
  have hp2 : G.IsPath (0, .pos) (3, .pos) [(0, .pos), (2, .pos), (3, .pos)] := by
    refine ⟨⟨rfl, rfl, ?_⟩, by decide⟩
    simp [Step, G, diamondBidirectedGraph]
  have hcomp_edges_in : ∀ e,
      (e = s((0, .pos), (1, .neg)) ∨ e = s((1, .pos), (3, .neg)) ∨
       e = s((0, .pos), (2, .neg)) ∨ e = s((2, .pos), (3, .neg))) →
      (ultrabubbleComponent G (0, .pos) (3, .neg)).Edge e := by
    rintro e (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, _, hp1, by simp [walkEdges]⟩
    · exact ⟨Or.inr (Or.inl rfl), _, hp1, by simp [walkEdges]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), _, hp2, by simp [walkEdges]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), _, hp2, by simp [walkEdges]⟩
  have hcomp_no_ext :
      ¬(ultrabubbleComponent G (0, .pos) (3, .neg)).Edge s((0, .neg), (3, .pos)) := by
    rintro ⟨_, p, hp, hpe⟩
    exact (path_edges_avoid_flips hp hpe).1 rfl
  -- Every step of `B` preserves the sign and moves strictly monotonically in `Fin.val`:
  have hstep_mono : ∀ a b : SignedNode (Fin 4),
      (ultrabubbleComponent G (0, .pos) (3, .neg)).toBidirectedGraph.Step a b →
      a.2 = b.2 ∧ (a.2 = .pos → a.1.val < b.1.val) ∧ (a.2 = .neg → b.1.val < a.1.val) := by
    intro a b hstep
    have h4 : ∀ (u v : Fin 4), u.val < v.val → s(a, b.flip) = s((u, .pos), (v, .neg)) →
        a.2 = b.2 ∧ (a.2 = .pos → a.1.val < b.1.val) ∧ (a.2 = .neg → b.1.val < a.1.val) := by
      intro u v huv heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · have hb' : b = (v, .pos) := by rw [← SignedNode.flip_flip b, hb]; rfl
        rw [hb']; exact ⟨rfl, fun _ => huv, (fun h => nomatch h)⟩
      · have hb' : b = (u, .neg) := by rw [← SignedNode.flip_flip b, hb]; rfl
        rw [hb']; exact ⟨rfl, (fun h => nomatch h), fun _ => huv⟩
    rcases hstep.1 with h1 | h2 | h3 | h4' | h5
    · exact h4 0 1 (by decide) h1
    · exact h4 1 3 (by decide) h2
    · exact h4 0 2 (by decide) h3
    · exact h4 2 3 (by decide) h4'
    · exact absurd (h5 ▸ hstep) hcomp_no_ext
  have hS : IsUltrabubbleSimplified G (0, .pos) (3, .neg) := by
    refine ⟨⟨by decide, ⟨_, hp1⟩, ?_, ?_⟩, ?_⟩
    · -- Separability
      intro x y hxy hnot _
      rcases hxy with h1 | h2 | h3 | h4 | h5
      · exact absurd (hcomp_edges_in _ (Or.inl h1)) hnot
      · exact absurd (hcomp_edges_in _ (Or.inr (Or.inl h2))) hnot
      · exact absurd (hcomp_edges_in _ (Or.inr (Or.inr (Or.inl h3)))) hnot
      · exact absurd (hcomp_edges_in _ (Or.inr (Or.inr (Or.inr h4)))) hnot
      · rw [Sym2.eq_iff] at h5
        rcases h5 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
    · -- Acyclicity
      intro v α β w ⟨hw, hlen⟩
      have hwalk_mono : ∀ (l : List (SignedNode (Fin 4))) (s t : SignedNode (Fin 4)),
          (ultrabubbleComponent G (0, .pos) (3, .neg)).toBidirectedGraph.IsWalk s t l →
          2 ≤ l.length →
          s.2 = t.2 ∧ (s.2 = .pos → s.1.val < t.1.val) ∧ (s.2 = .neg → t.1.val < s.1.val) := by
        intro l
        induction l with
        | nil => intro _ _ h _; simp [IsWalk] at h
        | cons a r ih =>
          intro s t hw' hlen'
          have hsa : a = s := Option.some.inj hw'.1
          subst a
          cases r with
          | nil => simp at hlen'
          | cons b r' =>
            have hst := hstep_mono s b (List.isChain_cons_cons.mp hw'.2.2).1
            cases r' with
            | nil =>
              have hbt : b = t := Option.some.inj (by simpa using hw'.2.1)
              exact hbt ▸ hst
            | cons c r'' =>
              have hrest := ih b t ⟨rfl, by simpa using hw'.2.1,
                (List.isChain_cons_cons.mp hw'.2.2).2⟩ (by simp)
              refine ⟨hst.1.trans hrest.1, fun hp => ?_, fun hn => ?_⟩
              · exact lt_trans (hst.2.1 hp) (hrest.2.1 (hst.1.symm.trans hp))
              · exact lt_trans (hrest.2.2 (hst.1.symm.trans hn)) (hst.2.2 hn)
      have hm := hwalk_mono w (v, α) (v, β) hw hlen
      cases α with
      | pos => exact Nat.lt_irrefl v.val (hm.2.1 rfl)
      | neg => exact Nat.lt_irrefl v.val (hm.2.2 rfl)
    · -- Minimality: any `w ∈ Fin 4 \ {0, 3}` is `1` or `2`; the opposite branch pulls
      -- `s((3, +), (0, -))` into `B₁`, contradicting `path_edges_avoid_flips`!
      intro w γ _ h0 h3 ⟨h1, _⟩
      have hsep1 := h1.2.2.1
      have hpull : ∀ (m : Fin 4), m ≠ w →
          G.Edge s((0, .pos), (m, .neg)) → G.Edge s((m, .pos), (3, .neg)) → False := by
        intro m hmw he1 he2
        have h1in : (ultrabubbleComponent G (0, .pos) (w, γ)).Edge s((0, .pos), (m, .neg)) := by
          by_contra hnot
          rcases hsep1 (0, .pos) (m, .neg) he1 hnot (Or.inl rfl) with h | h
          · cases h
          · have h' : (0 : Fin 4) = w := by simpa using congrArg Prod.fst h
            exact h0 h'.symm
        have hm_in : m ∈ (ultrabubbleComponent G (0, .pos) (w, γ)).verts :=
          ((ultrabubbleComponent G (0, .pos) (w, γ)).edge_mem_verts h1in).2
        have h2in : (ultrabubbleComponent G (0, .pos) (w, γ)).Edge s((m, .pos), (3, .neg)) := by
          by_contra hnot
          rcases hsep1 (m, .pos) (3, .neg) he2 hnot hm_in with h | h
          · cases h
          · have h' : m = w := by simpa using congrArg Prod.fst h
            exact hmw h'
        have h3_in : (3 : Fin 4) ∈ (ultrabubbleComponent G (0, .pos) (w, γ)).verts :=
          ((ultrabubbleComponent G (0, .pos) (w, γ)).edge_mem_verts h2in).2
        have h3in : (ultrabubbleComponent G (0, .pos) (w, γ)).Edge s((3, .pos), (0, .neg)) := by
          by_contra hnot
          have he3 : G.Edge s((3, .pos), (0, .neg)) := by
            rw [Sym2.eq_swap]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          rcases hsep1 (3, .pos) (0, .neg) he3 hnot h3_in with h | h
          · cases h
          · have h' : (3 : Fin 4) = w := by simpa using congrArg Prod.fst h
            exact h3 h'.symm
        obtain ⟨_, p, hp, hpe⟩ := h3in
        exact (path_edges_avoid_flips hp hpe).2.2.1 rfl
      match w with
      | ⟨0, _⟩ => exact h0 rfl
      | ⟨1, _⟩ =>
        exact hpull 2 (by simp [Fin.ext_iff]) (Or.inr (Or.inr (Or.inl rfl)))
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | ⟨2, _⟩ => exact hpull 1 (by simp [Fin.ext_iff]) (Or.inl rfl) (Or.inr (Or.inl rfl))
      | ⟨3, _⟩ => exact h3 rfl
  exact ⟨(isUltrabubbleComplex_iff_isUltrabubbleSimplified G (0, .pos) (3, .neg)).mpr hS, hS⟩

end BasicLemmas

end Papers.arxiv_2605_13074
