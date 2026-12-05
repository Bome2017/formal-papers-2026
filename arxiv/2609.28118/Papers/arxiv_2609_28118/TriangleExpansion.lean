module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Eulerian
public import Papers.arxiv_2609_28118.Defs

import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
import TauCeti.Combinatorics.Graph.Orientation.Basic

/-!
# FR-Triples on the Triangle Expansion of a Bridgeless Cubic Graph

This module proves that the triangle expansion `G^\triangle` of any finite loopless bridgeless
cubic multigraph `G` admits a Fan--Raspaud triple (three perfect matchings with empty common
intersection), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_28118.exists_three_even_cover`: every finite bridgeless multigraph can be
  covered by three even spanning subgraphs (via Jaeger's `8`-flow theorem over `(ZMod 2)^3`).
* `Papers.arxiv_2609_28118.exists_three_joins_empty_inter`: every finite loopless bridgeless
  cubic multigraph admits three joins with empty common intersection.
* `Papers.arxiv_2609_28118.extendJoinToMatching`: extension of an edge subset `J ⊆ E(G)` to an
  edge subset of `triangleExpansion G`.
* `Papers.arxiv_2609_28118.isPerfectMatching_extendJoinToMatching`: for any join `J` of a
  finite loopless cubic multigraph `G`, `extendJoinToMatching G J` is a perfect matching of
  `triangleExpansion G`.
* `Papers.arxiv_2609_28118.hasFRTriple_triangleExpansion`: the triangle expansion of any finite
  loopless bridgeless cubic multigraph admits an FR-triple.

## Source correspondence

Corresponds to Section 2 (`Manuscript.tex:85-197`, Figure
`fig:expansion`) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2609_28118

variable {α : Type u} {β : Type v}

/-! ### Even Subgraph Covers and Joins with Empty Intersection -/

/-- The edge set of every finite bridgeless multigraph can be covered by three even spanning
subgraphs. -/
theorem exists_three_even_cover {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hbr : IsBridgeless G) :
    ∃ C₁ C₂ C₃ : Set E(G),
      (G.restrict (Subtype.val '' C₁)).IsEven ∧
      (G.restrict (Subtype.val '' C₂)).IsEven ∧
      (G.restrict (Subtype.val '' C₃)).IsEven ∧
      C₁ ∪ C₂ ∪ C₃ = Set.univ := by
  let o := Graph.Orientation.ofEdgeEnds G
  obtain ⟨f, hf⟩ := o.exists_isNowhereZeroFlow_fin3_zmod2 ((isBridgeless_def G).mp hbr)
  rw [Graph.Orientation.isNowhereZeroFlow_def] at hf
  let C : Fin 3 → Set E(G) := fun i ↦ {e : E(G) | f e i ≠ 0}
  have hEven : ∀ i : Fin 3, (G.restrict (Subtype.val '' C i)).IsEven := by
    intro i
    have hfi : o.IsFlow (fun e ↦ f e i) :=
      hf.1.map (Pi.evalAddMonoidHom (fun _ : Fin 3 ↦ ZMod 2) i)
    have hrestr : (G.restrict {e | ∃ he : e ∈ E(G), f ⟨e, he⟩ i ≠ 0}).IsEven :=
      (o.isFlow_zmod2_iff_isEven_restrict (fun e ↦ f e i)).mp hfi
    have hset : Subtype.val '' C i = {e | ∃ he : e ∈ E(G), f ⟨e, he⟩ i ≠ 0} := by
      ext e
      simp only [C, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨e', he', hne, rfl⟩
        exact ⟨he', hne⟩
      · rintro ⟨he, hne⟩
        exact ⟨e, he, hne, rfl⟩
    rwa [hset]
  refine ⟨C 0, C 1, C 2, hEven 0, hEven 1, hEven 2, ?_⟩
  ext e
  simp only [C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_contra h
  push Not at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  apply hf.2 e
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem ncard_incidenceSet_eq_three {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) (v : V(G)) :
    (G.incidenceSet v.1).ncard = 3 := by
  have hdeg : G.degree v.1 = 3 := (isCubic_def G).mp hcubic v.1 v.2
  rw [G.degree_eq_ncard_add_ncard_of_finite v.1] at hdeg
  have hloop : G.loopSet v.1 = ∅ := by
    ext e
    simp only [Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
    exact G.not_isLoopAt e v.1
  rw [hloop, Set.ncard_empty, add_zero] at hdeg
  exact hdeg

private theorem incidenceSet_restrict_eq {G : Graph α β} (S : Set β) (x : α) :
    (G.restrict S).incidenceSet x = G.incidenceSet x ∩ S := by
  ext e
  simp only [Graph.mem_incidenceSet, Set.mem_inter_iff]
  constructor
  · rintro ⟨y, hlink⟩
    rw [Graph.restrict_isLink] at hlink
    exact ⟨hlink.2.inc_left, hlink.1⟩
  · rintro ⟨⟨y, hlink⟩, heS⟩
    exact ⟨y, by rw [Graph.restrict_isLink]; exact ⟨heS, hlink⟩⟩

private theorem isJoin_compl_of_isEven {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) {C : Set E(G)} (hC : (G.restrict (Subtype.val '' C)).IsEven) :
    IsJoin G Cᶜ := by
  rw [isJoin_def]
  intro v
  let H := G.restrict (Subtype.val '' C)
  have hHv : v.1 ∈ V(H) := by simp [H]
  have hEvenV : (H.incidenceSet v.1).Finite ∧ Even (H.degree v.1) :=
    (Graph.isEven_def H).mp hC v.1 hHv
  have hHloop : H.loopSet v.1 = ∅ := by
    ext e
    simp only [Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
    intro hl
    exact G.not_isLoopAt e v.1 (hl.mono Graph.restrict_le)
  have hHdeg : H.degree v.1 = (G.incidenceSet v.1 ∩ Subtype.val '' C).ncard := by
    rw [H.degree_eq_ncard_add_ncard hEvenV.1, hHloop, Set.ncard_empty, add_zero,
      incidenceSet_restrict_eq]
  have hEvenCard : Even (G.incidenceSet v.1 ∩ Subtype.val '' C).ncard :=
    hHdeg ▸ hEvenV.2
  have hfinG : (G.incidenceSet v.1).Finite :=
    (Set.finite_coe_iff.mp ‹Finite E(G)›).subset fun _ he ↦ he.edge_mem
  have hcard3 : (G.incidenceSet v.1).ncard = 3 := ncard_incidenceSet_eq_three hcubic v
  have hcompl :
      G.incidenceSet v.1 ∩ Subtype.val '' Cᶜ = G.incidenceSet v.1 \ (Subtype.val '' C) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff,
      Graph.mem_incidenceSet, Subtype.exists]
    constructor
    · rintro ⟨hinc, e', he', hnotC, rfl⟩
      refine ⟨hinc, ?_⟩
      rintro ⟨e'', he'', hC', heq⟩
      exact hnotC (by convert hC' using 1; exact Subtype.ext heq.symm)
    · rintro ⟨hinc, hnot⟩
      refine ⟨hinc, e, hinc.edge_mem, ?_, rfl⟩
      intro hmem
      exact hnot ⟨e, hinc.edge_mem, hmem, rfl⟩
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.incidenceSet v.1)
    (Subtype.val '' C) hfinG
  rw [hcard3, ← hcompl] at hsum
  rcases hEvenCard with ⟨k, hk⟩
  omega

/-- Every finite loopless bridgeless cubic multigraph admits three joins with empty common
intersection. -/
theorem exists_three_joins_empty_inter {G : Graph α β} [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hcubic : IsCubic G) (hbr : IsBridgeless G) :
    ∃ J₁ J₂ J₃ : Set E(G),
      IsJoin G J₁ ∧ IsJoin G J₂ ∧ IsJoin G J₃ ∧ J₁ ∩ J₂ ∩ J₃ = ∅ := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, huniv⟩ := exists_three_even_cover hbr
  refine ⟨C₁ᶜ, C₂ᶜ, C₃ᶜ,
    isJoin_compl_of_isEven hcubic hC₁,
    isJoin_compl_of_isEven hcubic hC₂,
    isJoin_compl_of_isEven hcubic hC₃, ?_⟩
  rw [← Set.compl_union, ← Set.compl_union, huniv, Set.compl_univ]

/-! ### Extending a Join to a Perfect Matching of `G^\triangle` -/

/-- Extension of an edge subset `J ⊆ E(G)` to `E(triangleExpansion G)`: includes every original
edge `Sum.inl e` with `e ∈ J`, and every intra-triangle edge `Sum.inr (v, s(e₁, e₂))` joining two
distinct edges `e₁, e₂ ∉ J` incident with `v`. -/
def extendJoinToMatching (G : Graph α β) (J : Set E(G)) : Set E(triangleExpansion G) :=
  { e : E(triangleExpansion G) |
    match e.1 with
    | Sum.inl e₀ => e₀ ∈ J
    | Sum.inr (v, s) =>
        ∃ e₁ e₂ : E(G), G.Inc e₁.1 v.1 ∧ G.Inc e₂.1 v.1 ∧ e₁ ≠ e₂ ∧
          s = s(e₁, e₂) ∧ e₁ ∉ J ∧ e₂ ∉ J }

/-- Unfolding lemma for `extendJoinToMatching`. -/
theorem extendJoinToMatching_def (G : Graph α β) (J : Set E(G)) :
    extendJoinToMatching G J =
      { e : E(triangleExpansion G) |
        match e.1 with
        | Sum.inl e₀ => e₀ ∈ J
        | Sum.inr (v, s) =>
            ∃ e₁ e₂ : E(G), G.Inc e₁.1 v.1 ∧ G.Inc e₂.1 v.1 ∧ e₁ ≠ e₂ ∧
              s = s(e₁, e₂) ∧ e₁ ∉ J ∧ e₂ ∉ J } := by rfl

/-- Membership of an original edge `Sum.inl e` in `extendJoinToMatching G J`. -/
@[simp]
theorem inl_mem_extendJoinToMatching_iff (G : Graph α β) (J : Set E(G)) (e : E(G))
    (he : Sum.inl e ∈ E(triangleExpansion G)) :
    (⟨Sum.inl e, he⟩ : E(triangleExpansion G)) ∈ extendJoinToMatching G J ↔ e ∈ J := by
  rfl

/-- Membership of an intra-triangle edge `Sum.inr (v, s)` in `extendJoinToMatching G J`. -/
@[simp]
theorem inr_mem_extendJoinToMatching_iff (G : Graph α β) (J : Set E(G))
    (v : V(G)) (s : Sym2 E(G)) (he : Sum.inr (v, s) ∈ E(triangleExpansion G)) :
    (⟨Sum.inr (v, s), he⟩ : E(triangleExpansion G)) ∈ extendJoinToMatching G J ↔
      ∃ e₁ e₂ : E(G), G.Inc e₁.1 v.1 ∧ G.Inc e₂.1 v.1 ∧ e₁ ≠ e₂ ∧
        s = s(e₁, e₂) ∧ e₁ ∉ J ∧ e₂ ∉ J := by
  rfl

private theorem triangleExpansion_inc_inl_iff {G : Graph α β} (e : E(G))
    (x : TriangleVertex G) :
    (triangleExpansion G).Inc (Sum.inl e) x ↔ x.1.2 = e := by
  constructor
  · rintro ⟨y, h⟩
    exact ((triangleExpansion_isLink_inl G e x y).mp h).1
  · intro hx
    have hinc : G.Inc e.1 x.1.1.1 := hx ▸ x.2
    obtain ⟨w, hw⟩ := hinc
    refine ⟨⟨(⟨w, hw.right_mem⟩, e), hw.inc_right⟩, ?_⟩
    exact (triangleExpansion_isLink_inl G e x _).mpr ⟨hx, rfl, hw⟩

private theorem triangleExpansion_inc_inr_iff {G : Graph α β} (v : V(G)) (s : Sym2 E(G))
    (x : TriangleVertex G) :
    (triangleExpansion G).Inc (Sum.inr (v, s)) x ↔
      x.1.1 = v ∧ ∃ e' : E(G), G.Inc e'.1 v.1 ∧ x.1.2 ≠ e' ∧ s = s(x.1.2, e') := by
  constructor
  · rintro ⟨y, h⟩
    rcases (triangleExpansion_isLink_inr G v s x y).mp h with ⟨hxv, hyv, hne, hs⟩
    exact ⟨hxv, y.1.2, hyv ▸ y.2, hne, hs⟩
  · rintro ⟨hxv, e', hinc', hne, hs⟩
    refine ⟨⟨(v, e'), hinc'⟩, ?_⟩
    exact (triangleExpansion_isLink_inr G v s x _).mpr ⟨hxv, rfl, hne, hs⟩

private theorem exists_three_inc_edges {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) (v : V(G)) :
    ∃ e₁ e₂ e₃ : E(G), e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      ∀ e : E(G), G.Inc e.1 v.1 ↔ e = e₁ ∨ e = e₂ ∨ e = e₃ := by
  have hcard : (G.incidenceSet v.1).ncard = 3 := ncard_incidenceSet_eq_three hcubic v
  rcases Set.ncard_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hset⟩
  have ha : G.Inc a v.1 := by
    have : a ∈ G.incidenceSet v.1 := by rw [hset]; simp
    rwa [Graph.mem_incidenceSet] at this
  have hb : G.Inc b v.1 := by
    have : b ∈ G.incidenceSet v.1 := by rw [hset]; simp
    rwa [Graph.mem_incidenceSet] at this
  have hc : G.Inc c v.1 := by
    have : c ∈ G.incidenceSet v.1 := by rw [hset]; simp
    rwa [Graph.mem_incidenceSet] at this
  refine ⟨⟨a, ha.edge_mem⟩, ⟨b, hb.edge_mem⟩, ⟨c, hc.edge_mem⟩,
    fun h ↦ hab (congrArg Subtype.val h),
    fun h ↦ hac (congrArg Subtype.val h),
    fun h ↦ hbc (congrArg Subtype.val h), ?_⟩
  intro e
  rw [← Graph.mem_incidenceSet, hset]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]

private theorem join_inc_cases {G : Graph α β}
    {J : Set E(G)} (hJ : IsJoin G J) (v : V(G))
    {e₁ e₂ e₃ : E(G)} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hinc : ∀ e : E(G), G.Inc e.1 v.1 ↔ e = e₁ ∨ e = e₂ ∨ e = e₃) :
    (e₁ ∈ J ∧ e₂ ∈ J ∧ e₃ ∈ J) ∨
      (e₁ ∈ J ∧ e₂ ∉ J ∧ e₃ ∉ J) ∨
      (e₁ ∉ J ∧ e₂ ∈ J ∧ e₃ ∉ J) ∨
      (e₁ ∉ J ∧ e₂ ∉ J ∧ e₃ ∈ J) := by
  have hJv := (isJoin_def G J).mp hJ v
  have hval_ne : ∀ {x y : E(G)}, x ≠ y → x.1 ≠ y.1 := fun h heq ↦ h (Subtype.ext heq)
  have hmem : ∀ a : β, a ∈ G.incidenceSet v.1 ∩ Subtype.val '' J ↔
      (a = e₁.1 ∧ e₁ ∈ J) ∨ (a = e₂.1 ∧ e₂ ∈ J) ∨ (a = e₃.1 ∧ e₃ ∈ J) := by
    intro a
    simp only [Set.mem_inter_iff, Graph.mem_incidenceSet, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨ha, a', ha', hJ', rfl⟩
      rcases (hinc ⟨a', ha'⟩).mp ha with rfl | rfl | rfl
      · exact .inl ⟨rfl, hJ'⟩
      · exact .inr (.inl ⟨rfl, hJ'⟩)
      · exact .inr (.inr ⟨rfl, hJ'⟩)
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩)
      · exact ⟨(hinc e₁).mpr (.inl rfl), e₁.1, e₁.2, h1, rfl⟩
      · exact ⟨(hinc e₂).mpr (.inr (.inl rfl)), e₂.1, e₂.2, h2, rfl⟩
      · exact ⟨(hinc e₃).mpr (.inr (.inr rfl)), e₃.1, e₃.2, h3, rfl⟩
  by_cases h1 : e₁ ∈ J <;> by_cases h2 : e₂ ∈ J <;> by_cases h3 : e₃ ∈ J
  · exact .inl ⟨h1, h2, h3⟩
  · exfalso
    have heq : G.incidenceSet v.1 ∩ Subtype.val '' J = {e₁.1, e₂.1} := by
      ext a; rw [hmem]; simp [h1, h2, h3]
    rw [heq, Set.ncard_pair (hval_ne h12)] at hJv
    omega
  · exfalso
    have heq : G.incidenceSet v.1 ∩ Subtype.val '' J = {e₁.1, e₃.1} := by
      ext a; rw [hmem]; simp [h1, h2, h3]
    rw [heq, Set.ncard_pair (hval_ne h13)] at hJv
    omega
  · exact .inr (.inl ⟨h1, h2, h3⟩)
  · exfalso
    have heq : G.incidenceSet v.1 ∩ Subtype.val '' J = {e₂.1, e₃.1} := by
      ext a; rw [hmem]; simp [h1, h2, h3]
    rw [heq, Set.ncard_pair (hval_ne h23)] at hJv
    omega
  · exact .inr (.inr (.inl ⟨h1, h2, h3⟩))
  · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
  · exfalso
    have heq : G.incidenceSet v.1 ∩ Subtype.val '' J = ∅ := by
      ext a; rw [hmem]; simp [h1, h2, h3]
    rw [heq, Set.ncard_empty] at hJv
    omega

private theorem not_three_notMem_join {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) {J : Set E(G)} (hJ : IsJoin G J) (v : V(G))
    {a b c : E(G)} (ha : G.Inc a.1 v.1) (hb : G.Inc b.1 v.1) (hc : G.Inc c.1 v.1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haJ : a ∉ J) (hbJ : b ∉ J) (hcJ : c ∉ J) : False := by
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := exists_three_inc_edges hcubic v
  have ha' := (hinc a).mp ha
  have hb' := (hinc b).mp hb
  have hc' := (hinc c).mp hc
  rcases join_inc_cases hJ v h12 h13 h23 hinc with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases ha' with rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl <;>
    contradiction

private theorem notMem_join_of_mem_sym2_inr {G : Graph α β} {J : Set E(G)}
    {v : V(G)} {s : Sym2 E(G)} {hs : Sum.inr (v, s) ∈ E(triangleExpansion G)}
    (hmem : (⟨Sum.inr (v, s), hs⟩ : E(triangleExpansion G)) ∈ extendJoinToMatching G J)
    {e : E(G)} (hes : e ∈ s) : e ∉ J := by
  rw [inr_mem_extendJoinToMatching_iff] at hmem
  rcases hmem with ⟨e₁, e₂, _, _, _, rfl, h1, h2⟩
  rcases Sym2.mem_iff.mp hes with rfl | rfl
  exacts [h1, h2]

/-- For every join `J` of a finite loopless cubic multigraph `G`, `extendJoinToMatching G J` is a
perfect matching of `triangleExpansion G`. -/
theorem isPerfectMatching_extendJoinToMatching {G : Graph α β} [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) {J : Set E(G)} (hJ : IsJoin G J) :
    (triangleExpansion G).IsPerfectMatching (extendJoinToMatching G J) := by
  rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e _ x hxl
    exact (triangleExpansion G).not_isLoopAt e.1 x hxl
  · rintro ⟨a, haE⟩ haM ⟨b, hbE⟩ hbM hne x ⟨hxa, hxb⟩
    cases a with
    | inl a₀ =>
      have hxa' : x.1.2 = a₀ := (triangleExpansion_inc_inl_iff a₀ x).mp hxa
      have haJ : a₀ ∈ J := (inl_mem_extendJoinToMatching_iff G J a₀ haE).mp haM
      cases b with
      | inl b₀ =>
        have hxb' : x.1.2 = b₀ := (triangleExpansion_inc_inl_iff b₀ x).mp hxb
        exact hne (Subtype.ext (congrArg Sum.inl (hxa'.symm.trans hxb')))
      | inr pb =>
        rcases pb with ⟨v, s⟩
        rcases (triangleExpansion_inc_inr_iff v s x).mp hxb with ⟨_, e', _, _, hs⟩
        have hnotJ : x.1.2 ∉ J :=
          notMem_join_of_mem_sym2_inr hbM (hs ▸ Sym2.mem_mk_left x.1.2 e')
        exact hnotJ (hxa' ▸ haJ)
    | inr pa =>
      rcases pa with ⟨v₁, s₁⟩
      rcases (triangleExpansion_inc_inr_iff v₁ s₁ x).mp hxa with ⟨hx1, e₁', hinc1', hne1', hs1⟩
      have hxnotJ : x.1.2 ∉ J :=
        notMem_join_of_mem_sym2_inr haM (hs1 ▸ Sym2.mem_mk_left x.1.2 e₁')
      have he1notJ : e₁' ∉ J :=
        notMem_join_of_mem_sym2_inr haM (hs1 ▸ Sym2.mem_mk_right x.1.2 e₁')
      cases b with
      | inl b₀ =>
        have hxb' : x.1.2 = b₀ := (triangleExpansion_inc_inl_iff b₀ x).mp hxb
        have hbJ : b₀ ∈ J := (inl_mem_extendJoinToMatching_iff G J b₀ hbE).mp hbM
        exact hxnotJ (hxb' ▸ hbJ)
      | inr pb =>
        rcases pb with ⟨v₂, s₂⟩
        rcases (triangleExpansion_inc_inr_iff v₂ s₂ x).mp hxb with ⟨hx2, e₂', hinc2', hne2', hs2⟩
        have hv : v₁ = v₂ := hx1.symm.trans hx2
        subst hv
        have he2notJ : e₂' ∉ J :=
          notMem_join_of_mem_sym2_inr hbM (hs2 ▸ Sym2.mem_mk_right x.1.2 e₂')
        have heq : e₁' = e₂' := by
          by_contra h12
          exact not_three_notMem_join hcubic hJ v₁ (hx1 ▸ x.2) hinc1' hinc2'
            hne1' hne2' h12 hxnotJ he1notJ he2notJ
        subst heq
        have hs : s₁ = s₂ := hs1.trans hs2.symm
        subst hs
        exact hne rfl
  · rintro ⟨x, _⟩
    let v : V(G) := x.1.1
    let e : E(G) := x.1.2
    have hve : G.Inc e.1 v.1 := x.2
    by_cases heJ : e ∈ J
    · refine ⟨⟨Sum.inl e, inl_mem_edgeSet_triangleExpansion G e⟩, ?_, ?_⟩
      · exact (inl_mem_extendJoinToMatching_iff G J e _).mpr heJ
      · exact (triangleExpansion_inc_inl_iff e x).mpr rfl
    · obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := exists_three_inc_edges hcubic v
      have hex : ∃ e' : E(G), G.Inc e'.1 v.1 ∧ e ≠ e' ∧ e' ∉ J := by
        have he_mem := (hinc e).mp hve
        rcases join_inc_cases hJ v h12 h13 h23 hinc with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rcases he_mem with rfl | rfl | rfl <;> contradiction
        · rcases he_mem with rfl | rfl | rfl
          · exact absurd h1 heJ
          · exact ⟨e₃, (hinc e₃).mpr (.inr (.inr rfl)), h23, h3⟩
          · exact ⟨e₂, (hinc e₂).mpr (.inr (.inl rfl)), h23.symm, h2⟩
        · rcases he_mem with rfl | rfl | rfl
          · exact ⟨e₃, (hinc e₃).mpr (.inr (.inr rfl)), h13, h3⟩
          · exact absurd h2 heJ
          · exact ⟨e₁, (hinc e₁).mpr (.inl rfl), h13.symm, h1⟩
        · rcases he_mem with rfl | rfl | rfl
          · exact ⟨e₂, (hinc e₂).mpr (.inr (.inl rfl)), h12, h2⟩
          · exact ⟨e₁, (hinc e₁).mpr (.inl rfl), h12.symm, h1⟩
          · exact absurd h3 heJ
      rcases hex with ⟨e', hinc', hne', he'J⟩
      have hsE : Sum.inr (v, s(e, e')) ∈ E(triangleExpansion G) :=
        (inr_mem_edgeSet_triangleExpansion_iff G v s(e, e')).mpr
          ⟨e, e', hve, hinc', hne', rfl⟩
      refine ⟨⟨Sum.inr (v, s(e, e')), hsE⟩, ?_, ?_⟩
      · exact (inr_mem_extendJoinToMatching_iff G J v s(e, e') hsE).mpr
          ⟨e, e', hve, hinc', hne', rfl, heJ, he'J⟩
      · exact (triangleExpansion_inc_inr_iff v s(e, e') x).mpr
          ⟨rfl, e', hinc', hne', rfl⟩

/-! ### Main Theorem: FR-Triples on `G^\triangle` -/

/-- The triangle expansion `G^\triangle` of any finite loopless bridgeless cubic multigraph `G`
admits a Fan--Raspaud triple (three perfect matchings with empty common intersection). -/
theorem hasFRTriple_triangleExpansion {G : Graph α β} [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hcubic : IsCubic G) (hbr : IsBridgeless G) :
    HasFRTriple (triangleExpansion G) := by
  obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hinter⟩ := exists_three_joins_empty_inter hcubic hbr
  rw [hasFRTriple_def]
  refine ⟨extendJoinToMatching G J₁, extendJoinToMatching G J₂, extendJoinToMatching G J₃, ?_⟩
  rw [isFRTriple_def]
  refine ⟨isPerfectMatching_extendJoinToMatching hcubic hJ₁,
    isPerfectMatching_extendJoinToMatching hcubic hJ₂,
    isPerfectMatching_extendJoinToMatching hcubic hJ₃, ?_⟩
  ext ⟨a, haE⟩
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩
  cases a with
  | inl e₀ =>
    have he1 : e₀ ∈ J₁ := (inl_mem_extendJoinToMatching_iff G J₁ e₀ haE).mp h1
    have he2 : e₀ ∈ J₂ := (inl_mem_extendJoinToMatching_iff G J₂ e₀ haE).mp h2
    have he3 : e₀ ∈ J₃ := (inl_mem_extendJoinToMatching_iff G J₃ e₀ haE).mp h3
    have hmem : e₀ ∈ J₁ ∩ J₂ ∩ J₃ := ⟨⟨he1, he2⟩, he3⟩
    rw [hinter] at hmem
    exact hmem
  | inr p =>
    rcases p with ⟨v, s⟩
    rcases (inr_mem_extendJoinToMatching_iff G J₁ v s haE).mp h1 with
      ⟨a₁, a₂, ha₁, ha₂, ha12, rfl, ha1J1, ha2J1⟩
    have ha1J2 : a₁ ∉ J₂ := notMem_join_of_mem_sym2_inr h2 (Sym2.mem_mk_left a₁ a₂)
    have ha2J2 : a₂ ∉ J₂ := notMem_join_of_mem_sym2_inr h2 (Sym2.mem_mk_right a₁ a₂)
    have ha1J3 : a₁ ∉ J₃ := notMem_join_of_mem_sym2_inr h3 (Sym2.mem_mk_left a₁ a₂)
    have ha2J3 : a₂ ∉ J₃ := notMem_join_of_mem_sym2_inr h3 (Sym2.mem_mk_right a₁ a₂)
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩ := exists_three_inc_edges hcubic v
    have hthird : ∃ f : E(G), G.Inc f.1 v.1 ∧ a₁ ≠ f ∧ a₂ ≠ f := by
      rcases (hinc a₁).mp ha₁ with rfl | rfl | rfl <;>
        rcases (hinc a₂).mp ha₂ with rfl | rfl | rfl
      · exact absurd rfl ha12
      · exact ⟨e₃, (hinc e₃).mpr (.inr (.inr rfl)), h13, h23⟩
      · exact ⟨e₂, (hinc e₂).mpr (.inr (.inl rfl)), h12, h23.symm⟩
      · exact ⟨e₃, (hinc e₃).mpr (.inr (.inr rfl)), h23, h13⟩
      · exact absurd rfl ha12
      · exact ⟨e₁, (hinc e₁).mpr (.inl rfl), h12.symm, h13.symm⟩
      · exact ⟨e₂, (hinc e₂).mpr (.inr (.inl rfl)), h23.symm, h12⟩
      · exact ⟨e₁, (hinc e₁).mpr (.inl rfl), h13.symm, h12.symm⟩
      · exact absurd rfl ha12
    rcases hthird with ⟨f, hfinc, ha1f, ha2f⟩
    have hfJ1 : f ∈ J₁ := by
      by_contra hf1
      exact not_three_notMem_join hcubic hJ₁ v ha₁ ha₂ hfinc ha12 ha1f ha2f ha1J1 ha2J1 hf1
    have hfJ2 : f ∈ J₂ := by
      by_contra hf2
      exact not_three_notMem_join hcubic hJ₂ v ha₁ ha₂ hfinc ha12 ha1f ha2f ha1J2 ha2J2 hf2
    have hfJ3 : f ∈ J₃ := by
      by_contra hf3
      exact not_three_notMem_join hcubic hJ₃ v ha₁ ha₂ hfinc ha12 ha1f ha2f ha1J3 ha2J3 hf3
    have hmem : f ∈ J₁ ∩ J₂ ∩ J₃ := ⟨⟨hfJ1, hfJ2⟩, hfJ3⟩
    rw [hinter] at hmem
    exact hmem

end Papers.arxiv_2609_28118
