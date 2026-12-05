module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Proving a conjecture
   concerning chromatic number, size and least eigenvalue", arXiv:2608.03271,
   https://arxiv.org/abs/2608.03271. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03271.Defs
public import PaperLib.Combinatorics.SimpleGraph.DiracCritical.SizeBound

import PaperLib.Combinatorics.SpectralGraph.Nosal

/-!
# Preliminaries for `arXiv:2608.03271`

Chromatic, vertex-critical, spectral, and cut-bound preliminaries for `arXiv:2608.03271`, plus
explicit spectral and chromatic calculations for the extremal families and `C₅ ⊔ tK₁`.

## Main declarations

- `Papers.arxiv_2608_03271.chromaticNumber_eq_cast_toNat`, `chromaticNumber_toNat_le_card`,
  `cliqueNum_le_chromaticNumber_toNat`, `two_le_chromaticNumber_toNat_of_edgeFinset_nonempty`,
  `choose_two_le_card_edgeFinset`: Section 2 chromatic and clique-size bounds.
- `minDegree_ge_of_isVertexCritical`, `degree_ge_of_isVertexCritical`,
  `card_ge_add_two_of_isVertexCritical`, `exists_critical_clique_of_small_size`,
  `dirac_size_bound`: vertex-critical degree, order, small-size critical clique, and Dirac
  edge-density bounds.
- `adjSpectralRadius_le_of_subgraph`, `adjSpectralRadius_le_of_hom_injective`,
  `adjSpectralRadius_induce_le`, `leastAdjEigenvalue_sq_le_size`,
  `leastAdjEigenvalue_sq_eq_size_iff_completeBipartite`,
  `leastAdjEigenvalue_sq_le_bipartite_cut`: spectral radius and least-eigenvalue bounds.
- `tangElphickEq_completeGraph_sum_bot`, `tangElphickEq_completeBipartiteGraph_sum_bot`,
  `leastAdjEigenvalue_cycleGraph_five_sum_bot`: explicit extremal and `C₅ ⊔ tK₁` computations.

## Source correspondence

Corresponds to `proofte.tex` (`arXiv:2608.03271`), Section 2
(`edge`, `order`, `lem:small-extremal-coloring`, `thm:dirac`, `subgraph`, `BIS`, `maxcut`), plus
explicit calculations for the Theorem 1 extremal families and Case 2.1 (`C₅ ⊔ tK₁`).

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2608_03271

/-! ### 1. Basic Chromatic, Clique, and Size Bounds -/

section BasicChromatic

/-- For any finite simple graph `G`, `(G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber`. -/
theorem chromaticNumber_eq_cast_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := by
  have := Fintype.ofFinite V
  exact ENat.natCast_toNat (lt_of_le_of_lt G.chromaticNumber_le_card (WithTop.coe_lt_top _)).ne

/-- For any finite simple graph `G`, `G.chromaticNumber.toNat ≤ Fintype.card V`. -/
theorem chromaticNumber_toNat_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ Fintype.card V :=
  Nat.cast_le.mp (by rw [chromaticNumber_eq_cast_toNat]; exact G.chromaticNumber_le_card)

/-- The clique number of a finite simple graph is at most its chromatic number. -/
theorem cliqueNum_le_chromaticNumber_toNat {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.chromaticNumber.toNat :=
  Nat.cast_le.mp (by rw [chromaticNumber_eq_cast_toNat]; exact G.cliqueNum_le_chromaticNumber)

/-- Every finite simple graph with at least one edge has chromatic number at least `2`. -/
theorem two_le_chromaticNumber_toNat_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    2 ≤ G.chromaticNumber.toNat := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hcl : G.IsClique ({u, v} : Finset V) := fun x hx y hy hxy ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact he | exact he.symm
    exact (Finset.card_pair he.ne ▸ hcl.card_le_cliqueNum).trans
      (cliqueNum_le_chromaticNumber_toNat G)

/-- Every finite simple graph has at least `C(χ(G), 2)` edges. -/
theorem choose_two_le_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.chromaticNumber.toNat).choose 2 ≤ G.edgeFinset.card := by
  classical
  set r : ℕ := G.chromaticNumber.toNat
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · rw [Nat.choose_eq_zero_of_lt hr2]; exact Nat.zero_le _
  · by_contra! hlt
    have hchi : G.chromaticNumber = (r : ℕ∞) := (chromaticNumber_eq_cast_toNat G).symm
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi.le
    let pairMap : Sym2 V → Finset (Fin r) :=
      Sym2.lift ⟨fun u v ↦ ({c u, c v} : Finset (Fin r)), fun _ _ ↦ Finset.pair_comm _ _⟩
    have himg_lt : (G.edgeFinset.image pairMap).card <
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin r))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨P, hPmem, hPnot⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hPmem).2
    have hno_edge : ∀ u v : V, G.Adj u v → ¬ (c u = i ∧ c v = j) := fun u v huv ⟨hu, hv⟩ ↦
      hPnot (Finset.mem_image.mpr ⟨s(u, v),
        SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ G.edgeSet from huv),
        by simp [pairMap, hu, hv]⟩)
    let c' : V → {k : Fin r // k ≠ j} := fun v ↦
      if hv : c v = j then ⟨i, hij⟩ else ⟨c v, hv⟩
    have hc'_valid : ∀ {u v : V}, G.Adj u v → c' u ≠ c' v := fun {u v} huv heq ↦ by
      have hdiff : c u ≠ c v := c.valid huv
      by_cases hu : c u = j <;> by_cases hv : c v = j
      · exact hdiff (hu.trans hv.symm)
      · simp only [c', hu, hv, ↓reduceDIte, Subtype.mk.injEq] at heq
        exact hno_edge v u huv.symm ⟨heq.symm, hu⟩
      · simp only [c', hu, hv, ↓reduceDIte, Subtype.mk.injEq] at heq
        exact hno_edge u v huv ⟨heq, hv⟩
      · simp only [c', hu, hv, ↓reduceDIte, Subtype.mk.injEq] at heq; exact hdiff heq
    have hcard_sub : Fintype.card {k : Fin r // k ≠ j} = r - 1 := by
      rw [Fintype.card_subtype_compl (· = j), Fintype.card_fin,
        show Fintype.card {x : Fin r // x = j} = 1 from Fintype.card_unique]
    have hle : G.chromaticNumber ≤ ((r - 1 : ℕ) : ℕ∞) :=
      (hcard_sub ▸ (SimpleGraph.Coloring.mk c' hc'_valid).colorable).chromaticNumber_le
    rw [hchi] at hle; have hnat : r ≤ r - 1 := Nat.cast_le.mp hle; omega

private lemma sym2_map_subtype_val_injective {V : Type*} (S : Set V) :
    Function.Injective (Sym2.map (Subtype.val : S → V)) := fun a b hab ↦ by
  induction a using Sym2.ind with | _ x₁ x₂ => induction b using Sym2.ind with | _ y₁ y₂ =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma map_edgeFinset_induce_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} {C : Finset V} (hC : G.IsNClique r C) :
    let f : Sym2 (C : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective (C : Set V)⟩
    let inC : Finset (Sym2 V) := (G.induce (C : Set V)).edgeFinset.map f
    inC ⊆ G.edgeFinset ∧ inC.card = r.choose 2 := by
  classical
  intro f inC
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
      exact SimpleGraph.mem_edgeFinset.mpr (show s(x.1, y.1) ∈ G.edgeSet from he')
  · let eIso : G.induce (C : Set V) ≃g (⊤ : SimpleGraph (C : Set V)) :=
      ⟨Equiv.refl _, fun {a b} ↦
        ⟨fun h ↦ hC.isClique a.2 b.2 (Subtype.val_injective.ne h), fun h ↦ h.ne⟩⟩
    have hcardC : Fintype.card (C : Set V) = r := by simpa using hC.card_eq
    rw [Finset.card_map, eIso.card_edgeFinset_eq,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardC]

/-- If a finite simple graph `G` has a `χ`-clique and `C(χ, 2)` edges, then `χ ≤ |V|` and
`G ≃g K_χ ⊔ (|V| - χ) K₁`. -/
theorem iso_completeGraph_sum_bot_of_isNClique_of_card_edgeFinset_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} {C : Finset V} (hC : G.IsNClique χ C)
    (hm : G.edgeFinset.card = χ.choose 2) :
    χ ≤ Fintype.card V ∧
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin χ) ⊕g
        (⊥ : SimpleGraph (Fin (Fintype.card V - χ)))) := by
  classical
  refine ⟨hC.card_eq ▸ Finset.card_le_univ C, ?_⟩
  let f : Sym2 (C : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective (C : Set V)⟩
  obtain ⟨hinC_sub, hinC_card⟩ := map_edgeFinset_induce_clique hC
  have hinC_eq : (G.induce (C : Set V)).edgeFinset.map f = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hinC_sub (by rw [hinC_card, hm])
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v := fun u v ↦ ⟨fun huv ↦ by
    obtain ⟨e', _, he'⟩ := Finset.mem_map.mp
      (hinC_eq ▸ SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ G.edgeSet from huv))
    induction e' using Sym2.ind with | _ x y =>
      change s(x.1, y.1) = s(u, v) at he'; rw [Sym2.eq_iff] at he'
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ x.2, h2 ▸ y.2, huv.ne⟩
      · exact ⟨h2 ▸ y.2, h1 ▸ x.2, huv.ne⟩,
    fun ⟨hu, hv, huv⟩ ↦ hC.isClique hu hv huv⟩
  have hcompl_card : (Cᶜ : Finset V).card = Fintype.card V - χ := by
    rw [Finset.card_compl, hC.card_eq]
  let eC := C.equivFinOfCardEq hC.card_eq
  let splitEquiv : V ≃ (C : Set V) ⊕ (Cᶜ : Finset V) :=
    { toFun := fun v ↦ if hv : v ∈ C then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by dsimp; split_ifs <;> rfl
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [show v ∈ C from hv]
        · simp [show v ∉ C from Finset.mem_compl.mp hv] }
  let totalEquiv := splitEquiv.trans
    (Equiv.sumCongr eC ((Cᶜ : Finset V).equivFinOfCardEq hcompl_card))
  refine ⟨⟨totalEquiv, fun {u v} ↦ ?_⟩⟩
  change (SimpleGraph.completeGraph (Fin χ) ⊕g
    (⊥ : SimpleGraph (Fin (Fintype.card V - χ)))).Adj (totalEquiv u) (totalEquiv v) ↔ G.Adj u v
  rw [hadj_iff]
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
    simp [totalEquiv, splitEquiv, hu, hv, SimpleGraph.sum_adj,
      SimpleGraph.completeGraph_eq_top, eC.injective.eq_iff, Subtype.mk.injEq]

end BasicChromatic

/-! ### 2. Section 2 Vertex-Critical and Dirac Bounds -/

section VertexCritical

/-- Every `r`-vertex-critical finite simple graph (`1 ≤ r`) has minimum degree at least
`r - 1`. -/
theorem minDegree_ge_of_isVertexCritical {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r) (hr : 1 ≤ r) :
    r - 1 ≤ G.minDegree :=
  hG.sub_one_le_minDegree hr

/-- Every vertex in an `r`-vertex-critical finite simple graph has degree at least `r - 1`. -/
theorem degree_ge_of_isVertexCritical {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsVertexCritical r) (v : V) :
    r - 1 ≤ G.degree v :=
  hG.sub_one_le_degree v

/-- Every non-complete `r`-vertex-critical finite simple graph with `3 ≤ r` has at least
`r + 2` vertices. -/
theorem card_ge_add_two_of_isVertexCritical {V : Type*} [Fintype V] {G : SimpleGraph V}
    {r : ℕ} (hG : G.IsVertexCritical r) (hr : 3 ≤ r) (hne : G ≠ ⊤) :
    r + 2 ≤ Fintype.card V :=
  hG.add_two_le_card_of_ne_top hr hne

private lemma colorable_of_induce_colorable_and_degree_lt {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {C₀ : Finset W} {m : ℕ}
    (hC₀ : (H.induce (C₀ : Set W)).Colorable m) (hdeg : ∀ v ∉ C₀, H.degree v < m) :
    H.Colorable m := by
  classical
  have hstep : ∀ S : Finset W, S ⊆ C₀ᶜ →
      (H.induce ((C₀ ∪ S : Finset W) : Set W)).Colorable m := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.union_empty]; exact hC₀
    | @insert v S' _ ih =>
      intro hsub
      obtain ⟨c⟩ := ih (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx))
      have hv_not_C₀ : v ∉ C₀ := Finset.mem_compl.mp (hsub (Finset.mem_insert_self v S'))
      let T : Finset W := C₀ ∪ S'
      let used : Finset (Fin m) := ((H.neighborFinset v).filter (· ∈ T)).attach.image
        fun w ↦ c ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
      have hlt : used.card < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have h1 : used.card ≤ (H.neighborFinset v).card :=
          (Finset.card_image_le.trans_eq Finset.card_attach).trans (Finset.card_filter_le _ _)
        exact (SimpleGraph.card_neighborFinset_eq_degree H v ▸ h1).trans_lt (hdeg v hv_not_C₀)
      obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hT'_eq : C₀ ∪ insert v S' = insert v T := by
        ext x; simp only [T, Finset.mem_union, Finset.mem_insert]; tauto
      have mem_T : ∀ {z : W}, z ∈ C₀ ∪ insert v S' → z ≠ v → z ∈ T := fun hz hzv ↦
        (Finset.mem_insert.mp (hT'_eq ▸ hz)).resolve_left hzv
      refine ⟨SimpleGraph.Coloring.mk (fun x ↦
        if hx : x.1 = v then α₀ else c ⟨x.1, mem_T x.2 hx⟩) ?_⟩
      intro x y hxy heq; rw [SimpleGraph.induce_adj] at hxy
      by_cases hxv : x.1 = v <;> by_cases hyv : y.1 = v
      · exact hxy.ne (hxv.trans hyv.symm)
      · simp only [hxv, hyv, ↓reduceDIte] at heq; rw [hxv] at hxy
        exact hα₀ (Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H v y.1).mpr hxy, mem_T y.2 hyv⟩⟩,
          Finset.mem_attach _ _, heq.symm⟩)
      · simp only [hxv, hyv, ↓reduceDIte] at heq; rw [hyv] at hxy
        exact hα₀ (Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H v x.1).mpr hxy.symm, mem_T x.2 hxv⟩⟩,
          Finset.mem_attach _ _, heq⟩)
      · simp only [hxv, hyv, ↓reduceDIte] at heq
        exact c.valid (SimpleGraph.induce_adj.mpr hxy) heq
  have hcol_univ := hstep C₀ᶜ le_rfl
  rw [Finset.union_compl, Finset.coe_univ] at hcol_univ
  exact (SimpleGraph.colorable_congr (SimpleGraph.induceUnivIso H)).mp hcol_univ

/-- Every finite `r`-chromatic simple graph (`r ≥ 2`) with at most `C(r, 2) + r - 2` edges
contains an `r`-clique `C` such that deleting any vertex of `C` is `(r - 1)`-colorable. -/
theorem exists_critical_clique_of_small_size {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) (hchi : G.chromaticNumber.toNat = r)
    (hm : G.edgeFinset.card ≤ r.choose 2 + r - 2) :
    ∃ C : Finset V, G.IsNClique r C ∧ ∀ u ∈ C, (G.induce ({u}ᶜ : Set V)).Colorable (r - 1) := by
  classical
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hge := choose_two_le_card_edgeFinset G
    rw [hchi, show Nat.choose 2 2 = 1 by decide] at hge
    rw [show Nat.choose 2 2 = 1 by decide] at hm
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp (by omega : G.edgeFinset.card = 1)
    induction e using Sym2.ind with | _ x y =>
      have he : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (he_eq ▸ Finset.mem_singleton_self _)
      have hC : G.IsNClique 2 ({x, y} : Finset V) := ⟨fun a ha b hb hab ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact he | exact he.symm, Finset.card_pair he.ne⟩
      refine ⟨{x, y}, hC, fun u hu ↦ ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1)) ?_⟩⟩
      intro a b hab _
      have hs : s(a.1, b.1) = s(x, y) := Finset.mem_singleton.mp (he_eq ▸
        SimpleGraph.mem_edgeFinset.mpr
          (show s(a.1, b.1) ∈ G.edgeSet from SimpleGraph.induce_adj.mp hab))
      rw [Sym2.eq_iff] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hs with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩ <;> rcases hu with rfl | rfl <;>
        first | exact a.2 (Set.mem_singleton_iff.mpr ha_eq)
              | exact b.2 (Set.mem_singleton_iff.mpr hb_eq)
  · have hchi_enat : G.chromaticNumber = (r : ℕ∞) := by
      rw [← chromaticNumber_eq_cast_toNat G, hchi]
    obtain ⟨S, hS⟩ := SimpleGraph.exists_induce_isVertexCritical hchi_enat
    have h1_le : 1 ≤ r.choose 2 := by
      have := Nat.choose_le_choose 2 (show 2 ≤ r by omega); norm_num at this; exact this
    have hS_top : G.induce S = ⊤ := by
      by_contra hne
      have hcard := card_ge_add_two_of_isVertexCritical hS hr3 hne
      have hdeg_sum : (r - 1) * Fintype.card S ≤ 2 * (G.induce S).edgeFinset.card := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
        calc (r - 1) * Fintype.card S = ∑ _v : S, (r - 1) := by simp [mul_comm]
          _ ≤ ∑ v : S, (G.induce S).degree v :=
            Finset.sum_le_sum fun v _ ↦ degree_ge_of_isVertexCritical hS v
      have hedge_le : (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
        rw [← Finset.card_map ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective S⟩]
        refine Finset.card_le_card fun e he ↦ ?_
        obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        induction e' using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
          exact SimpleGraph.mem_edgeFinset.mpr (show s(a.1, b.1) ∈ G.edgeSet from he')
      have hmul : (r - 1) * (r + 2) ≤ 2 * G.edgeFinset.card :=
        (Nat.mul_le_mul_left _ hcard).trans (by omega)
      have hchoose : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
      have hle_lt : (r - 1) * (r + 2) ≤ r * (r - 1) + 2 * r - 4 := by omega
      zify [show 1 ≤ r by omega, show 4 ≤ r * (r - 1) + 2 * r by nlinarith] at hle_lt; linarith
    let C : Finset V := S.toFinset
    have hC_card : C.card = r := by
      have hchi_S : (G.induce S).chromaticNumber = (r : ℕ∞) := hS.chromaticNumber_eq
      rw [hS_top, SimpleGraph.chromaticNumber_top] at hchi_S
      simpa [C] using Nat.cast_injective hchi_S
    have hC_clique : G.IsNClique r C := ⟨fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Set.mem_toFinset] at hx hy
      have hadj : (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        rw [hS_top]; exact fun h ↦ hxy (congrArg Subtype.val h)
      exact SimpleGraph.induce_adj.mp hadj, hC_card⟩
    refine ⟨C, hC_clique, fun u hu ↦ ?_⟩
    let f : Sym2 (C : Set V) ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective (C : Set V)⟩
    obtain ⟨hinC_sub, hinC_card⟩ := map_edgeFinset_induce_clique hC_clique
    have hdiff_le : (G.edgeFinset \ (G.induce (C : Set V)).edgeFinset.map f).card ≤ r - 2 := by
      rw [Finset.card_sdiff_of_subset hinC_sub, hinC_card]; omega
    let C₀ : Finset ({u}ᶜ : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ C
    have hC₀_card : C₀.card = r - 1 := by
      rw [show C₀.card = (C.erase u).card from Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hy).2⟩, rfl⟩),
        Finset.card_erase_of_mem hu, hC_card]
    let eqv := C₀.equivFinOfCardEq hC₀_card
    refine colorable_of_induce_colorable_and_degree_lt
      ⟨SimpleGraph.Coloring.mk eqv fun hxy heq ↦ hxy.ne (eqv.injective heq)⟩ fun x hx ↦ ?_
    have hxC : x.1 ∉ C := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    let edgeInj : V ↪ Sym2 V := ⟨fun w ↦ s(x.1, w), fun w₁ w₂ h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> first | exact h2 | exact h2.trans h1⟩
    have hGu_deg : (G.induce ({u}ᶜ : Set V)).degree x ≤
        (G.edgeFinset \ (G.induce (C : Set V)).edgeFinset.map f).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, ← Finset.card_map edgeInj]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hy
      refine Finset.mem_sdiff.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (show s(x.1, y.1) ∈ G.edgeSet from hy), fun hmem ↦ ?_⟩
      obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hmem
      induction e' using Sym2.ind with | _ a b =>
        change s(a.1, b.1) = s(x.1, y.1) at he'; rw [Sym2.eq_iff] at he'
        rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> first | exact hxC (h1 ▸ a.2) | exact hxC (h2 ▸ b.2)
    omega

/-- **Dirac's theorem (1957)**: every non-complete `r`-vertex-critical finite simple graph with
`4 ≤ r` satisfies `(r - 1) * |V(G)| + r - 3 ≤ 2 * |E(G)|`. -/
theorem dirac_size_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsVertexCritical r) (hr : 4 ≤ r) (hne : G ≠ ⊤) :
    (r - 1) * Fintype.card V + (r - 3) ≤ 2 * G.edgeFinset.card :=
  hG.add_sub_three_le_two_mul_card_edgeFinset hr hne

end VertexCritical

/-! ### 3. Spectral Monotonicity, Cut Bounds, and Least Eigenvalues -/

section SpectralBounds

/-- Spanning subgraph monotonicity for the adjacency spectral radius. -/
theorem adjSpectralRadius_le_of_subgraph {V : Type*} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_mono hHG

/-- Adjacency spectral radius monotonicity under injective graph homomorphisms. -/
theorem adjSpectralRadius_le_of_hom_injective {W V : Type*} [Fintype W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj]
    (f : F →g G) (hf : Function.Injective f) :
    F.adjSpectralRadius ≤ G.adjSpectralRadius :=
  f.adjSpectralRadius_le_of_injective hf

/-- Adjacency spectral radius of an induced subgraph is at most that of the ambient graph. -/
theorem adjSpectralRadius_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).adjSpectralRadius ≤ G.adjSpectralRadius :=
  G.adjSpectralRadius_induce_le S

/-- Average-degree lower bound on the adjacency spectral radius: `2|E(G)| / |V(G)| ≤ λ₁(G)`. -/
theorem two_mul_card_edgeFinset_div_card_le_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤ G.adjSpectralRadius := by
  have havg := G.avgDegree_le_adjSpectralRadius
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rwa [hsum] at havg

/-- For any finite simple graph `G` with at least one edge, `λ(G)^2 ≤ |E(G)|`. -/
theorem leastAdjEigenvalue_sq_le_size {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.leastAdjEigenvalue ^ 2 ≤ (G.edgeFinset.card : ℝ) :=
  G.leastAdjEigenvalue_sq_le_card_edgeFinset hne

private def completeBipartiteSumBotIso (t a b : ℕ) :
    ((⊥ : SimpleGraph (Fin t)) ⊕g SimpleGraph.completeMultipartiteGraphFin ![a, b]) ≃g
      (completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))) where
  toFun
    | Sum.inl x => Sum.inr x
    | Sum.inr ⟨0, j⟩ => Sum.inl (Sum.inl j)
    | Sum.inr ⟨1, j⟩ => Sum.inl (Sum.inr j)
  invFun
    | Sum.inr x => Sum.inl x
    | Sum.inl (Sum.inl j) => Sum.inr ⟨0, j⟩
    | Sum.inl (Sum.inr j) => Sum.inr ⟨1, j⟩
  left_inv := by
    rintro (x | ⟨i, j⟩)
    · rfl
    · fin_cases i <;> rfl
  right_inv := by rintro ((j | j) | x) <;> rfl
  map_rel_iff' := by
    rintro (x | ⟨i₁, j₁⟩) (y | ⟨i₂, j₂⟩)
    · simp
    · fin_cases i₂ <;> simp [SimpleGraph.sum_adj]
    · fin_cases i₁ <;> simp [SimpleGraph.sum_adj]
    · fin_cases i₁ <;> fin_cases i₂ <;>
        simp [SimpleGraph.sum_adj, completeBipartiteGraph_adj, Sum.isLeft, Sum.isRight]

/-- A finite simple graph `G` with at least one edge satisfies `λ(G)^2 = |E(G)|` if and only if
`G` is isomorphic to `K_{a,b} ⊔ (|V| - a - b) K₁` for some `a, b ≥ 1` with `a + b ≤ |V|`. -/
theorem leastAdjEigenvalue_sq_eq_size_iff_completeBipartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    G.leastAdjEigenvalue ^ 2 = (G.edgeFinset.card : ℝ) ↔
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - a - b)))) := by
  rw [G.leastAdjEigenvalue_sq_eq_card_edgeFinset_iff hne]
  constructor
  · rintro ⟨t, a, b, ha, hb, ⟨e⟩⟩
    let e' := e.trans (completeBipartiteSumBotIso t a b)
    have hcard : Fintype.card V = a + b + t := by
      simpa [Fintype.card_sum, Fintype.card_fin, add_assoc] using Fintype.card_congr e'.toEquiv
    have ht : t = Fintype.card V - a - b := by omega
    subst ht; exact ⟨a, b, ha, hb, by omega, ⟨e'⟩⟩
  · rintro ⟨a, b, ha, hb, _, ⟨e'⟩⟩
    exact ⟨Fintype.card V - a - b, a, b, ha, hb,
      ⟨e'.trans (completeBipartiteSumBotIso (Fintype.card V - a - b) a b).symm⟩⟩

/-- Exact edge-partition identity for a vertex cut `(X, Xᶜ)`:
`|E(G)| = |E(G[X, Xᶜ])| + |E(G[X])| + |E(G[Xᶜ])|`. -/
theorem card_edgeFinset_eq_between_add_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    [DecidableRel (G.between (X : Set V) (X : Set V)ᶜ).Adj]
    [DecidableRel (G.induce (X : Set V)).Adj]
    [DecidableRel (G.induce ((Xᶜ : Finset V) : Set V)).Adj] :
    G.edgeFinset.card =
      (G.between (X : Set V) (X : Set V)ᶜ).edgeFinset.card +
        (G.induce (X : Set V)).edgeFinset.card +
        (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card := by
  let H := G.between (X : Set V) (X : Set V)ᶜ
  let mapS (S : Finset V) : Sym2 (S : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, sym2_map_subtype_val_injective (S : Set V)⟩
  let EX := (G.induce (X : Set V)).edgeFinset.map (mapS X)
  let EXc := (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.map (mapS Xᶜ)
  have mem_ind : ∀ {S : Finset V} [Fintype (G.induce (S : Set V)).edgeSet] (u v : V),
      s(u, v) ∈ (G.induce (S : Set V)).edgeFinset.map (mapS S) ↔
        G.Adj u v ∧ u ∈ S ∧ v ∈ S := fun {S} _ u v ↦ ⟨fun h ↦ by
    obtain ⟨e', he', heq⟩ := Finset.mem_map.mp h
    induction e' using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'
      change s(a.1, b.1) = s(u, v) at heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ h2 ▸ he', h1 ▸ a.2, h2 ▸ b.2⟩
      · exact ⟨h2 ▸ h1 ▸ he'.symm, h2 ▸ b.2, h1 ▸ a.2⟩,
    fun ⟨huv, hu, hv⟩ ↦ Finset.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
      SimpleGraph.mem_edgeFinset.mpr (show s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (G.induce (S : Set V)).edgeSet
        from SimpleGraph.induce_adj.mpr huv), rfl⟩⟩
  have hdisj1 : Disjoint H.edgeFinset EX := Finset.disjoint_left.mpr fun e heH heX ↦ by
    induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH; rw [mem_ind] at heX
      rcases heH.2 with ⟨_, hv⟩ | ⟨hu, _⟩ <;> first | exact hv heX.2.2 | exact hu heX.2.1
  have hdisj2 : Disjoint (H.edgeFinset ∪ EX) EXc := Finset.disjoint_left.mpr fun e heU heXc ↦ by
    induction e using Sym2.ind with | _ u v =>
      rw [mem_ind] at heXc
      rcases Finset.mem_union.mp heU with heH | heX
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
        rcases heH.2 with ⟨hu, _⟩ | ⟨_, hv⟩ <;>
          first | exact (Finset.mem_compl.mp heXc.2.1) hu | exact (Finset.mem_compl.mp heXc.2.2) hv
      · rw [mem_ind] at heX; exact (Finset.mem_compl.mp heXc.2.1) heX.2.1
  have hunion : G.edgeFinset = H.edgeFinset ∪ EX ∪ EXc := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H,
        SimpleGraph.between_adj, Finset.mem_coe, Set.mem_compl_iff, EX, EXc, mem_ind,
        Finset.mem_compl]; tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_map, Finset.card_map]

/-- Bipartite cut bound for an eigenvector of `λ(G)`, together with the edge-partition
identity on the sign cut `(X, Xᶜ)`. -/
theorem leastAdjEigenvalue_sq_le_bipartite_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ x = G.leastAdjEigenvalue • x)
    [DecidableRel (G.between ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)
      ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)ᶜ).Adj]
    [DecidableRel (G.induce ((Finset.univ.filter fun v ↦ 0 ≤ x v) : Set V)).Adj]
    [DecidableRel (G.induce (((Finset.univ.filter fun v ↦ 0 ≤ x v)ᶜ : Finset V) : Set V)).Adj] :
    let X : Finset V := Finset.univ.filter fun v ↦ 0 ≤ x v
    let H := G.between (X : Set V) (X : Set V)ᶜ
    H.IsBipartite ∧ H ≤ G ∧ (G.edgeFinset.Nonempty → H.edgeFinset.Nonempty) ∧
      G.leastAdjEigenvalue ^ 2 ≤ (H.edgeFinset.card : ℝ) ∧
      G.edgeFinset.card = H.edgeFinset.card +
        (G.induce (X : Set V)).edgeFinset.card +
        (G.induce ((Xᶜ : Finset V) : Set V)).edgeFinset.card := by
  intro X H
  obtain ⟨hBip, hLe, hHne, hsq⟩ := G.leastAdjEigenvalue_sq_le_card_edgeFinset_between_compl hx heig
  exact ⟨hBip, hLe, hHne, hsq, card_edgeFinset_eq_between_add_induce_compl G X⟩

end SpectralBounds

/-! ### 4. Extremal Graph Families and `C₅` Spectral Computations -/

section ExtremalComputations

private lemma card_edgeFinset_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  have hdegL : ∀ u : V, (G ⊕g H).degree (.inl u) = G.degree u := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ W)]
    congr 1; ext x; rcases x with _ | _ <;> simp [SimpleGraph.sum_adj]
  have hdegR : ∀ w : W, (G ⊕g H).degree (.inr w) = H.degree w := fun w ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map (⟨Sum.inr, Sum.inr_injective⟩ : W ↪ V ⊕ W)]
    congr 1; ext x; rcases x with _ | _ <;> simp [SimpleGraph.sum_adj]
  have hsum : ∑ x : V ⊕ W, (G ⊕g H).degree x = (∑ u : V, G.degree u) + ∑ w : W, H.degree w := by
    rw [Fintype.sum_sum_type]
    congr 1 <;> exact Finset.sum_congr rfl fun z _ ↦ by first | exact hdegL z | exact hdegR z
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum; omega

private lemma card_edgeFinset_bot_fin (t : ℕ) [Fintype (⊥ : SimpleGraph (Fin t)).edgeSet] :
    (⊥ : SimpleGraph (Fin t)).edgeFinset.card = 0 :=
  Finset.card_eq_zero.mpr (by
    ext e; induction e using Sym2.ind with | _ _ _ =>
      exact iff_of_false (fun h ↦ SimpleGraph.mem_edgeFinset.mp h) (Finset.notMem_empty _))

/-- Adding isolated vertices to a graph with at least one edge leaves the least adjacency
eigenvalue unchanged. -/
theorem leastAdjEigenvalue_sum_bot {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hne : H.edgeFinset.Nonempty) (t : ℕ)
    [DecidableRel (H ⊕g (⊥ : SimpleGraph (Fin t))).Adj] :
    (H ⊕g (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue = H.leastAdjEigenvalue := by
  classical
  let G := H ⊕g (⊥ : SimpleGraph (Fin t))
  obtain ⟨e, he⟩ := hne
  have hW : Nonempty W := by induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  have hGne : G.edgeFinset.Nonempty := by
    induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      exact ⟨s(.inl u, .inl v),
        SimpleGraph.mem_edgeFinset.mpr (show s(.inl u, .inl v) ∈ G.edgeSet by simpa [G] using he)⟩
  have hG_neg := G.leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hGne
  have hquad : ∀ x : W ⊕ Fin t → ℝ,
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (x ∘ Sum.inl) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (x ∘ Sum.inl)) := fun x ↦ by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply, G,
      SimpleGraph.sum_adj, Finset.mul_sum, mul_ite]
  have hle : G.leastAdjEigenvalue ≤ H.leastAdjEigenvalue := by
    obtain ⟨u, hu_ne, hu_eig⟩ := H.exists_eigenvector_leastAdjEigenvalue
    let v : W ⊕ Fin t → ℝ := Sum.elim u 0
    have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (funext fun w ↦ congrFun h0 (.inl w))
    have hv_ray : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = H.leastAdjEigenvalue * (v ⬝ᵥ v) := by
      rw [hquad v, show v ⬝ᵥ v = u ⬝ᵥ u by simp [v, dotProduct, Fintype.sum_sum_type]]
      change u ⬝ᵥ (H.adjMatrix ℝ *ᵥ u) = H.leastAdjEigenvalue * (u ⬝ᵥ u)
      rw [hu_eig, dotProduct_smul, smul_eq_mul]
    exact G.leastAdjEigenvalue_le_of_dotProduct_mulVec hv_ne hv_ray.le
  have hge : H.leastAdjEigenvalue ≤ G.leastAdjEigenvalue := by
    obtain ⟨x, hx_ne, hx_eig⟩ := G.exists_eigenvector_leastAdjEigenvalue
    have hxR : ∀ a : Fin t, x (.inr a) = 0 := fun a ↦ by
      have hrow := congrFun hx_eig (.inr a)
      rw [show (G.adjMatrix ℝ *ᵥ x) (.inr a) = 0 by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix_apply, G,
          SimpleGraph.sum_adj]] at hrow
      rcases mul_eq_zero.mp (by simpa using hrow.symm : G.leastAdjEigenvalue * x (.inr a) = 0) with
        hlam | hx0
      · linarith
      · exact hx0
    let y : W → ℝ := x ∘ Sum.inl
    have hy_ne : y ≠ 0 := fun h0 ↦ hx_ne (funext fun z ↦ match z with
      | .inl w => congrFun h0 w | .inr a => hxR a)
    have hy_ray : y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) = G.leastAdjEigenvalue * (y ⬝ᵥ y) := by
      rw [← hquad x, show y ⬝ᵥ y = x ⬝ᵥ x by simp [y, dotProduct, Fintype.sum_sum_type, hxR],
        hx_eig, dotProduct_smul, smul_eq_mul]
    exact H.leastAdjEigenvalue_le_of_dotProduct_mulVec hy_ne hy_ray.le
  exact le_antisymm hle hge

/-- Chromatic number of `K_k ⊔ t K₁` (`1 ≤ k`). -/
theorem chromaticNumber_toNat_completeGraph_sum_bot {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).chromaticNumber.toNat = k := by
  have hbot : (⊥ : SimpleGraph (Fin t)).chromaticNumber ≤ (1 : ℕ∞) := by
    rcases isEmpty_or_nonempty (Fin t) with _ | _
    · rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]; exact bot_le
    · rw [SimpleGraph.chromaticNumber_bot]
  have hchi : (SimpleGraph.completeGraph (Fin k) ⊕g
      (⊥ : SimpleGraph (Fin t))).chromaticNumber = (k : ℕ∞) := by
    rw [SimpleGraph.chromaticNumber_sum, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    exact max_eq_left (hbot.trans (by exact_mod_cast hk))
  rw [hchi, ENat.toNat_natCast]

/-- Edge count of `K_k ⊔ t K₁`. -/
theorem card_edgeFinset_completeGraph_sum_bot (k t : ℕ)
    [DecidableRel (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).Adj] :
    (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).edgeFinset.card =
      k.choose 2 := by
  classical
  rw [card_edgeFinset_sum]
  let eIso : SimpleGraph.completeGraph (Fin k) ≃g (⊤ : SimpleGraph (Fin k)) :=
    ⟨Equiv.refl _, fun {a b} ↦ by simp [SimpleGraph.completeGraph_eq_top]⟩
  rw [eIso.card_edgeFinset_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, card_edgeFinset_bot_fin, add_zero]

/-- Least adjacency eigenvalue of `K_k ⊔ t K₁` (`2 ≤ k`) is `-1`. -/
theorem leastAdjEigenvalue_completeGraph_sum_bot {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    [DecidableRel (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).Adj] :
    (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue = -1 := by
  classical
  have hne : (SimpleGraph.completeGraph (Fin k)).edgeFinset.Nonempty :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top]
      simp [Fin.ext_iff]⟩
  rw [leastAdjEigenvalue_sum_bot (SimpleGraph.completeGraph (Fin k)) hne t]
  have hle :=
    (SimpleGraph.completeGraph (Fin k)).leastAdjEigenvalue_le_neg_one_of_edgeFinset_nonempty hne
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx_ne, hx_eig⟩ :=
    (SimpleGraph.completeGraph (Fin k)).exists_eigenvector_leastAdjEigenvalue
  have hquad : x ⬝ᵥ ((SimpleGraph.completeGraph (Fin k)).adjMatrix ℝ *ᵥ x) + x ⬝ᵥ x =
      (∑ i : Fin k, x i) ^ 2 := by
    have hsplit : ∀ i : Fin k,
        (∑ j : Fin k, (SimpleGraph.completeGraph (Fin k)).adjMatrix ℝ i j * x j) + x i =
          ∑ j : Fin k, x j := fun i ↦ by
      have hdiag : (∑ j : Fin k, if i ≠ j then x j else 0) + x i = ∑ j : Fin k, x j := by
        rw [← Finset.sum_erase_add Finset.univ x (Finset.mem_univ i), ← Finset.sum_filter]
        congr 1; exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
      simpa [SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top] using hdiag
    calc x ⬝ᵥ ((SimpleGraph.completeGraph (Fin k)).adjMatrix ℝ *ᵥ x) + x ⬝ᵥ x
        = ∑ i : Fin k, x i *
            ((∑ j : Fin k, (SimpleGraph.completeGraph (Fin k)).adjMatrix ℝ i j * x j) + x i) := by
          simp [dotProduct, Matrix.mulVec, mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin k, x i) ^ 2 := by simp_rw [hsplit]; rw [← Finset.sum_mul, sq]
  have hnn : 0 ≤ ((SimpleGraph.completeGraph (Fin k)).leastAdjEigenvalue + 1) * (x ⬝ᵥ x) := by
    rw [add_mul, one_mul, show (SimpleGraph.completeGraph (Fin k)).leastAdjEigenvalue * (x ⬝ᵥ x) =
      x ⬝ᵥ ((SimpleGraph.completeGraph (Fin k)).adjMatrix ℝ *ᵥ x) by
        rw [hx_eig, dotProduct_smul, smul_eq_mul], hquad]
    exact sq_nonneg _
  have hxx : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  exact le_antisymm hle (by nlinarith)

/-- Every `K_k ⊔ t K₁` (`2 ≤ k`) attains equality in the Tang--Elphick inequality. -/
theorem tangElphickEq_completeGraph_sum_bot {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    [DecidableRel (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))).Adj] :
    tangElphickEq (SimpleGraph.completeGraph (Fin k) ⊕g (⊥ : SimpleGraph (Fin t))) := by
  rw [tangElphickEq_iff, chromaticNumber_toNat_completeGraph_sum_bot (by omega) t,
    card_edgeFinset_completeGraph_sum_bot, leastAdjEigenvalue_completeGraph_sum_bot hk t]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hreal : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← hk1]; exact_mod_cast hnat
    linarith
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have : (0 : ℝ) ≤ k.choose 2 := Nat.cast_nonneg _; linarith
  rw [show ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) by rw [Nat.cast_mul, hk1],
    hchoose, show ((-1 : ℝ) ^ 2 - 1) = 0 by norm_num]
  simp only [mul_zero, zero_mul, sub_zero]
  rw [show (k : ℝ) * ((k : ℝ) - 1) / 2 + 1 - (-1 : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) - 1) / 2 by ring,
    Real.sqrt_sq hnonneg]; ring

/-- `K_{a,b} ⊔ t K₁` (`1 ≤ a`, `1 ≤ b`) has at least one edge. -/
theorem edgeFinset_nonempty_completeBipartiteGraph_sum_bot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (t : ℕ) [DecidableRel (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))).edgeFinset.Nonempty := by
  refine ⟨s(.inl (.inl ⟨0, ha⟩), .inl (.inr ⟨0, hb⟩)), ?_⟩
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sum_adj]
  simp [completeBipartiteGraph_adj]

/-- Chromatic number of `K_{a,b} ⊔ t K₁` (`1 ≤ a`, `1 ≤ b`) is `2`. -/
theorem chromaticNumber_toNat_completeBipartiteGraph_sum_bot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (t : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))).chromaticNumber.toNat =
      2 := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩; have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have hbot : (⊥ : SimpleGraph (Fin t)).chromaticNumber ≤ (2 : ℕ∞) := by
    rcases isEmpty_or_nonempty (Fin t) with _ | _
    · rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]; exact bot_le
    · rw [SimpleGraph.chromaticNumber_bot]; norm_num
  rw [show (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).chromaticNumber = 2 by
    rw [SimpleGraph.chromaticNumber_sum, SimpleGraph.CompleteBipartiteGraph.chromaticNumber]
    exact max_eq_left hbot]; rfl

/-- Edge count of `K_{a,b} ⊔ t K₁` is `a * b`. -/
theorem card_edgeFinset_completeBipartiteGraph_sum_bot (a b t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))).edgeFinset.card =
      a * b := by
  classical
  let K := completeBipartiteGraph (Fin a) (Fin b)
  rw [card_edgeFinset_sum, show K.edgeFinset.card = a * b by
    have hdegL : ∀ i : Fin a, K.degree (.inl i) = b := fun i ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, show K.neighborFinset (.inl i) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by
            ext x; rcases x with _ | _ <;> simp [K, completeBipartiteGraph_adj],
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdegR : ∀ j : Fin b, K.degree (.inr j) = a := fun j ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, show K.neighborFinset (.inr j) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by
            ext x; rcases x with _ | _ <;> simp [K, completeBipartiteGraph_adj],
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ x : Fin a ⊕ Fin b, K.degree x = 2 * (a * b) := by
      rw [Fintype.sum_sum_type]; simp [hdegL, hdegR, mul_comm]; ring
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum; omega,
    card_edgeFinset_bot_fin, add_zero]

/-- Squared least adjacency eigenvalue of `K_{a,b} ⊔ t K₁` (`1 ≤ a`, `1 ≤ b`) is `a * b`. -/
theorem leastAdjEigenvalue_sq_completeBipartiteGraph_sum_bot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (t : ℕ) [DecidableRel (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue ^ 2 = ((a * b : ℕ) : ℝ) := by
  let G := completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))
  have hne := edgeFinset_nonempty_completeBipartiteGraph_sum_bot ha hb t
  rw [← card_edgeFinset_completeBipartiteGraph_sum_bot a b t,
    leastAdjEigenvalue_sq_eq_size_iff_completeBipartite G hne]
  have hcard : Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin t) = a + b + t := by
    simp [Fintype.card_sum, Fintype.card_fin, add_assoc]
  have ht : t = Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin t) - a - b := by omega
  exact ⟨a, b, ha, hb, by omega, ⟨{
    toEquiv := Equiv.sumCongr (Equiv.refl _) (finCongr ht)
    map_rel_iff' := by rintro (x | x) (y | y) <;> simp [G, SimpleGraph.sum_adj] }⟩⟩

/-- Every `K_{a,b} ⊔ t K₁` (`1 ≤ a`, `1 ≤ b`) attains equality in the Tang--Elphick
inequality. -/
theorem tangElphickEq_completeBipartiteGraph_sum_bot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b) ⊕g
      (⊥ : SimpleGraph (Fin t))).Adj] :
    tangElphickEq (completeBipartiteGraph (Fin a) (Fin b) ⊕g (⊥ : SimpleGraph (Fin t))) := by
  rw [tangElphickEq_iff, chromaticNumber_toNat_completeBipartiteGraph_sum_bot ha hb t,
    card_edgeFinset_completeBipartiteGraph_sum_bot a b t,
    leastAdjEigenvalue_sq_completeBipartiteGraph_sum_bot ha hb t]
  norm_num

private lemma cycle5_sos_id (τ : ℝ) (hτ : τ ^ 2 = τ + 1) (y : Fin 5 → ℝ) :
    2 * (y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 + y 4 * y 0) +
        τ * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) =
      τ * (y 0 + (τ - 1) * (y 1 + y 4)) ^ 2 + (y 1 + y 2 - (τ - 1) * y 4) ^ 2 +
        τ * (y 3 + (τ - 1) * (y 2 + y 4)) ^ 2 := by
  have h1 : τ * (τ - 1) = 1 := by linear_combination hτ
  have h2 : (τ - 1) ^ 2 = 2 - τ := by linear_combination hτ
  have h3 : τ * (τ - 1) ^ 2 = τ - 1 := by linear_combination (τ - 1) * hτ
  linear_combination -((y 1 + y 4) ^ 2 + (y 2 + y 4) ^ 2) * h3 - y 4 ^ 2 * h2 -
    (2 * y 0 * (y 1 + y 4) + 2 * y 3 * (y 2 + y 4)) * h1

/-- The least adjacency eigenvalue of `C₅ ⊔ t K₁` is `-(1 + √5) / 2` and its square is
`(3 + √5) / 2`. -/
theorem leastAdjEigenvalue_cycleGraph_five_sum_bot (t : ℕ)
    [DecidableRel (SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin t))).Adj] :
    (SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue =
        -(1 + Real.sqrt 5) / 2 ∧
      (SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue ^ 2 =
        (3 + Real.sqrt 5) / 2 := by
  classical
  let τ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hτ_sq : τ ^ 2 = τ + 1 := by dsimp [τ]; nlinarith [h5]
  have hτ_pos : 0 < τ := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5); dsimp [τ]; linarith
  have hC5_ne : (SimpleGraph.cycleGraph 5).edgeFinset.Nonempty := ⟨s(0, 1), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]; decide⟩
  have hadj5 : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔
      (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := by decide
  have hquad_C5 : ∀ y : Fin 5 → ℝ,
      y ⬝ᵥ ((SimpleGraph.cycleGraph 5).adjMatrix ℝ *ᵥ y) =
        2 * (y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 + y 4 * y 0) := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, SimpleGraph.adjMatrix_apply, hadj5]
    norm_num; ring
  have hdot_C5 : ∀ y : Fin 5 → ℝ, y ⬝ᵥ y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 :=
    fun y ↦ by simp only [dotProduct, Fin.sum_univ_five]; ring
  have hC5_le : (SimpleGraph.cycleGraph 5).leastAdjEigenvalue ≤ -τ := by
    let u : Fin 5 → ℝ := ![2, -τ, τ - 1, τ - 1, -τ]
    have hu_ne : u ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [u] at h00
    have hray : u ⬝ᵥ ((SimpleGraph.cycleGraph 5).adjMatrix ℝ *ᵥ u) ≤ (-τ) * (u ⬝ᵥ u) := by
      rw [hquad_C5 u, hdot_C5 u]; dsimp [u]; nlinarith [hτ_sq]
    exact (SimpleGraph.cycleGraph 5).leastAdjEigenvalue_le_of_dotProduct_mulVec hu_ne hray
  have hC5_ge : -τ ≤ (SimpleGraph.cycleGraph 5).leastAdjEigenvalue := by
    obtain ⟨y, hy_ne, hy_eig⟩ := (SimpleGraph.cycleGraph 5).exists_eigenvector_leastAdjEigenvalue
    have hnn : 0 ≤ ((SimpleGraph.cycleGraph 5).leastAdjEigenvalue + τ) * (y ⬝ᵥ y) := by
      rw [add_mul, show (SimpleGraph.cycleGraph 5).leastAdjEigenvalue * (y ⬝ᵥ y) =
        y ⬝ᵥ ((SimpleGraph.cycleGraph 5).adjMatrix ℝ *ᵥ y) by
          rw [hy_eig, dotProduct_smul, smul_eq_mul], hquad_C5 y, hdot_C5 y, cycle5_sos_id τ hτ_sq y]
      positivity
    have hyy : 0 < y ⬝ᵥ y := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
    nlinarith
  have hlam : (SimpleGraph.cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin t))).leastAdjEigenvalue = -τ :=
    (leastAdjEigenvalue_sum_bot (SimpleGraph.cycleGraph 5) hC5_ne t).trans
      (le_antisymm hC5_le hC5_ge)
  exact ⟨by rw [hlam]; dsimp [τ]; ring, by rw [hlam]; dsimp [τ]; nlinarith [h5]⟩

end ExtremalComputations

end Papers.arxiv_2608_03271
