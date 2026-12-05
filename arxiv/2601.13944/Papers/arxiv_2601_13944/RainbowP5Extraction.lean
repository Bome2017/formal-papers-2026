module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark
   Budden, "Gallai-Ramsey Numbers for $\ell$-Connected Graphs", arXiv:2601.13944,
   https://arxiv.org/abs/2601.13944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13944.Defs
public import Papers.arxiv_2601_13944.ConnectivityAndK5

import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cardinality and $\ell$-Connectivity Extraction Lemmas for Rainbow-$P_5$-Free Templates

Extracts monochromatic $\ell$-vertex-connected subgraphs (and fixed-order $\ell$-vertex-connected
subgraphs in $\mathcal{F}_n^\ell$) from Thomason–Wagner templates `(b)`, `(c)`, `(d)`, and `(e)`,
together with the color-count bound `k ≤ n` for exact nearly monochromatic colorings, all proved
strictly under standard Lean axioms.

## Main declarations

- `le_of_isNearlyMonochromatic_of_isExactEdgeLabeling`
- `hasMonochromaticFamilyCopy_of_isNearlyMonochromatic`
- `hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isNearlyMonochromatic`
- `hasMonochromaticFamilyCopy_of_isP5TypeD`
- `hasMonochromaticFamilyCopy_of_isP5TypeE`
- `hasMonochromaticFamilyCopy_of_isDominantColorPartition`
- `hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isDominantColorPartition`

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944`):
- Section 2 (lines 167–302): cardinality and connectivity extraction lemmas used in
  Theorems 2.2–2.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

private lemma topGet_symm {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) {x y : V}
    (h : x ≠ y) : C.get x y h = C.get y x h.symm :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma nodup3_unpk {α : Type*} {a b c : α} (h : [a, b, c].Nodup) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

/-- In an exact `k`-coloring of `K_n` that is nearly monochromatic, at most `n` colors can appear,
so `k ≤ n`. -/
theorem le_of_isNearlyMonochromatic_of_isExactEdgeLabeling {k n : ℕ}
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)} (hC : IsExactEdgeLabeling C)
    (hnm : IsNearlyMonochromatic C) : k ≤ n := by
  rw [isNearlyMonochromatic_iff] at hnm
  obtain ⟨a, c₁, hc₁⟩ := hnm
  let g : Option ↑(Finset.univ.erase a) → Fin k := fun
    | none => c₁
    | some x => C.get a x.1 (Finset.mem_erase.mp x.2).1.symm
  have hsurj : Function.Surjective g := fun c ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := isExactEdgeLabeling_top_iff.mp hC c
    by_cases hxa : x = a
    · subst hxa; exact ⟨some ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩⟩, rfl⟩
    · by_cases hya : y = a
      · subst hya; exact ⟨some ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩⟩,
          (topGet_symm C hxy).symm⟩
      · exact ⟨none, (hc₁ hxy hxa hya).symm⟩
  have hle := Fintype.card_le_of_surjective g hsurj
  rw [Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin] at hle
  have hpos : 1 ≤ n := Fin.pos a; omega

/-- Every nearly monochromatic coloring of `K_V` with `|V| ≥ ℓ + 2` contains a monochromatic
`ℓ`-vertex-connected subgraph (`K_V - a`). -/
theorem hasMonochromaticFamilyCopy_of_isNearlyMonochromatic {V K : Type*} [Fintype V] {ℓ : ℕ}
    (hV : ℓ + 2 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K}
    (hnm : IsNearlyMonochromatic C) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  rw [isNearlyMonochromatic_iff] at hnm; obtain ⟨a, c₁, hc₁⟩ := hnm
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
  let S : Finset V := Finset.univ.erase a
  refine ⟨c₁, S, SimpleGraph.IsVertexConnected.mono (G := ⊤) (fun x y hxy ↦ ?_) ?_⟩
  · have hne : x.1 ≠ y.1 := Subtype.val_injective.ne hxy
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x.1 y.1).mpr
      ⟨hne, hc₁ hne (Finset.mem_erase.mp x.2).1 (Finset.mem_erase.mp y.2).1⟩
  · rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_coe_set_eq,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ]
    exact_mod_cast (by omega : ℓ + 1 ≤ Fintype.card V - 1)

/-- Every nearly monochromatic coloring of `K_V` with `|V| ≥ n + 1` and `n ≥ ℓ + 1` contains a
monochromatic `ℓ`-vertex-connected subgraph of order `n`. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isNearlyMonochromatic
    {V K : Type*} [Fintype V] {ℓ n : ℕ} (hℓn : ℓ + 1 ≤ n) (hV : n + 1 ≤ Fintype.card V)
    {C : SimpleGraph.TopEdgeLabeling V K} (hnm : IsNearlyMonochromatic C) :
    HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C := by
  classical
  rw [isNearlyMonochromatic_iff] at hnm; obtain ⟨a, c₁, hc₁⟩ := hnm
  have hle : n ≤ (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  rw [hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_iff_induce]
  refine ⟨c₁, S, hScard, SimpleGraph.IsVertexConnected.mono (G := ⊤) (fun x y hxy ↦ ?_) ?_⟩
  · have hne : x.1 ≠ y.1 := Subtype.val_injective.ne hxy
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x.1 y.1).mpr
      ⟨hne, hc₁ hne (Finset.mem_erase.mp (hSsub x.2)).1 (Finset.mem_erase.mp (hSsub y.2)).1⟩
  · rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_coe_set_eq,
      Set.encard_coe_eq_coe_finsetCard, hScard]
    exact_mod_cast hℓn

/-- Every template-`(d)` coloring of `K_V` with `|V| ≥ ℓ + 3` contains a monochromatic
`ℓ`-vertex-connected subgraph in color `c₁` (spanned by `(V \ {a, b, c}) ∪ {b, c}`). -/
theorem hasMonochromaticFamilyCopy_of_isP5TypeD {V K : Type*} [Fintype V] {ℓ : ℕ}
    (hV : ℓ + 3 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K} (hD : IsP5TypeD C) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  rw [isP5TypeD_iff] at hD
  obtain ⟨a, b, c, c₁, c₂, c₃, c₄, hvnod, _, hc2, hc3, _, hc4, hall⟩ := hD
  obtain ⟨hab, hac, _⟩ := nodup3_unpk hvnod
  let A : Finset V := Finset.univ \ {a, b, c}; let B : Finset V := {b, c}
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    simp only [A, B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hxA hxB
    rcases hxB with rfl | rfl <;> tauto
  have hAcard : ℓ ≤ A.card := by
    have hle : ({a, b, c} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hc1_out : ∀ {x y : V} (h : x ≠ y), x ∈ A → y ≠ a → (C.labelGraph c₁).Adj x y :=
    fun {x y} h hxA hya ↦ by
      refine (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨h, ?_⟩
      simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hxA
      have hm := hall h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h1 | h2 | h3 | h4
      · exact h1
      · exfalso; rcases Sym2.eq_iff.mp ((hc2 h).mp h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · exfalso; rcases Sym2.eq_iff.mp ((hc3 h).mp h3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · exfalso; rcases hc4 h h4 with hs | rfl | rfl
        · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        · exact hxA.1 rfl
        · exact hya rfl
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
  refine ⟨c₁, A ∪ B, isVertexConnected_induce_clique_join hdisj hAcard
    (Finset.card_pos.mpr ⟨b, by simp [B]⟩)
    (fun x hx y hy hxy ↦ hc1_out hxy hx (fun h ↦ by simp [A, h] at hy))
    (fun x hx y hy ↦ hc1_out (fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)) hx (by
      simp only [B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> [exact hab.symm; exact hac.symm]))⟩

/-- Every template-`(e)` coloring of `K_V` with `|V| ≥ ℓ + 4` contains a monochromatic
`ℓ`-vertex-connected subgraph in color `c₁` (spanned by `(V \ {a, b, c, d}) ∪ {a, b, c, d}`). -/
theorem hasMonochromaticFamilyCopy_of_isP5TypeE {V K : Type*} [Fintype V] {ℓ : ℕ}
    (hV : ℓ + 4 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K} (hE : IsP5TypeE C) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  rw [isP5TypeE_iff] at hE
  obtain ⟨a, b, c, d, c₁, _, _, _, _, _, _, hc2, hc3, hc4, hall⟩ := hE
  let B : Finset V := {a, b, c, d}; let A : Finset V := Finset.univ \ B
  have hdisj : Disjoint A B := disjoint_sdiff_self_left
  have hAcard : ℓ ≤ A.card := by
    have hle : B.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hc1_out : ∀ {x y : V} (h : x ≠ y), x ∈ A → (C.labelGraph c₁).Adj x y := fun {x y} h hx ↦ by
    refine (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr ⟨h, ?_⟩
    have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hxB
    have hm := hall h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h1 | h2 | h3 | h4
    · exact h1
    · exfalso; rcases hc2 h h2 with hs | hs <;>
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exfalso; rcases (hc3 h).mp h3 with hs | hs <;>
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · exfalso; rcases (hc4 h).mp h4 with hs | hs <;>
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
  exact ⟨c₁, A ∪ B, isVertexConnected_induce_clique_join hdisj hAcard
    (Finset.card_pos.mpr ⟨a, by simp [B]⟩) (fun x hx y _ hxy ↦ hc1_out hxy hx)
    (fun x hx y hy ↦ hc1_out (fun h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)) hx)⟩

private lemma domFinsetParts {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {C : SimpleGraph.TopEdgeLabeling V (Fin k)} (hC : IsExactEdgeLabeling C) {d : Fin k}
    (hdom : IsDominantColorPartition C d) :
    ∃ Q : Fin k → Finset V, (∀ ⦃i j : Fin k⦄, i ≠ j → Disjoint (Q i) (Q j)) ∧
      (Finset.univ : Finset (Fin k)).biUnion Q = Finset.univ ∧
      (∀ i ∈ Finset.univ.erase d, 2 ≤ (Q i).card) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y) (i : Fin k), x ∈ Q i → y ∈ Q i →
        C.get x y h = d ∨ C.get x y h = i) ∧
      (∀ ⦃x y : V⦄ (h : x ≠ y) (i j : Fin k), i ≠ j → x ∈ Q i → y ∈ Q j → C.get x y h = d) := by
  rw [isDominantColorPartition_def] at hdom
  obtain ⟨P, hPpart, hPwithin, hPcross⟩ := hdom
  let Q : Fin k → Finset V := fun i ↦ (Set.toFinite (P i)).toFinset
  have hmem : ∀ {x : V} {i : Fin k}, x ∈ Q i ↔ x ∈ P i := fun {x i} ↦
    (Set.toFinite (P i)).mem_toFinset
  refine ⟨Q, fun i j hij ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_, fun i hi ↦ ?_,
    fun x y hxy i hx hy ↦ hPwithin hxy i (hmem.mp hx) (hmem.mp hy),
    fun x y hxy i j hij hx hy ↦ hPcross hxy i j hij (hmem.mp hx) (hmem.mp hy)⟩
  · obtain ⟨_, _, huniq⟩ := hPpart x
    exact hij ((huniq i (hmem.mp hxi)).trans (huniq j (hmem.mp hxj)).symm)
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, _⟩ ↦ trivial, fun _ ↦ let ⟨i, hi, _⟩ := hPpart x; ⟨i, hmem.mpr hi⟩⟩
  · have hnc := two_le_ncard_parts_of_isDominantColorPartition hC hPpart hPwithin hPcross
      (Finset.mem_erase.mp hi).1
    rwa [Set.ncard_eq_toFinset_card (P i) (Set.toFinite (P i))] at hnc

/-- Every exact `k`-coloring (`2 ≤ k`) with a dominant color partition `d` contains a
monochromatic `ℓ`-vertex-connected subgraph whenever `ℓ ≤ 2 * (k - 2)`. -/
theorem hasMonochromaticFamilyCopy_of_isDominantColorPartition {V : Type*} [Finite V]
    {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ ≤ 2 * (k - 2))
    {C : SimpleGraph.TopEdgeLabeling V (Fin k)} (hC : IsExactEdgeLabeling C)
    {d : Fin k} (hdom : IsDominantColorPartition C d) :
    HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨Q, hQ_disj, _, hQ_two, _, hPcross⟩ := domFinsetParts hC hdom
  let I : Finset (Fin k) := Finset.univ.erase d
  have hI_disj : (I : Set (Fin k)).PairwiseDisjoint Q := fun _ _ _ _ hij ↦ hQ_disj hij
  have hadj : ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j →
      (C.labelGraph d).IsCompleteBetween (Q i : Set V) (Q j : Set V) := fun i j _ _ hij x hx y hy ↦
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
      ⟨fun h ↦ Finset.disjoint_left.mp (hQ_disj hij) hx (h ▸ hy), hPcross _ i j hij hx hy⟩
  have hIcard : I.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
  have hlen : ℓ + 1 ≤ (I.biUnion Q).card := by
    rw [Finset.card_biUnion hI_disj]
    have hsum : 2 * I.card ≤ ∑ i ∈ I, (Q i).card := by
      have := Finset.sum_le_sum hQ_two; rwa [Finset.sum_const, smul_eq_mul, mul_comm] at this
    omega
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
  exact ⟨d, I.biUnion Q,
    isVertexConnected_induce_multipartite_of_two_le I Q hI_disj hadj hQ_two hlen (by omega)⟩

/-- Every exact `k`-coloring of `K_m` (`n ≤ m`) with a dominant color partition `d` contains a
monochromatic `ℓ`-vertex-connected subgraph of order `n` whenever `ℓ ≤ 2 * (k - 2)` and
`ℓ + 3 ≤ n`. -/
theorem hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_of_isDominantColorPartition
    {k m ℓ n : ℕ} (hℓ : ℓ ≤ 2 * (k - 2)) (hℓn : ℓ + 3 ≤ n) (hnm : n ≤ m)
    {C : SimpleGraph.TopEdgeLabeling (Fin m) (Fin k)} (hC : IsExactEdgeLabeling C)
    {d : Fin k} (hdom : IsDominantColorPartition C d) :
    HasMonochromaticFamilyCopy (vertexConnectedOrderFamily ℓ n) C := by
  classical
  obtain ⟨Q, hQ_disj, hQ_cov, hQ_two, hPwithin, hPcross⟩ := domFinsetParts hC hdom
  let I : Finset (Fin k) := Finset.univ.erase d
  have hI_disj : (I : Set (Fin k)).PairwiseDisjoint Q := fun _ _ _ _ hij ↦ hQ_disj hij
  have hIcard : I.card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
  have htotal : (Q d).card + ∑ i ∈ I, (Q i).card = m := by
    have hU : (Finset.univ : Finset (Fin k)).biUnion Q = Q d ∪ I.biUnion Q := by
      rw [← Finset.insert_erase (Finset.mem_univ d), Finset.biUnion_insert]
    have hdm : Disjoint (Q d) (I.biUnion Q) := Finset.disjoint_left.mpr fun x hxd hxI ↦ by
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxI
      exact Finset.disjoint_left.mp (hQ_disj (Finset.mem_erase.mp hi).1.symm) hxd hxi
    have hcard := congrArg Finset.card (hQ_cov.symm.trans hU)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdm,
      Finset.card_biUnion hI_disj] at hcard
    exact hcard.symm
  rw [hasMonochromaticFamilyCopy_vertexConnectedOrderFamily_iff_induce]
  by_cases hsum_le : ∑ i ∈ I, (Q i).card ≤ n
  · have hr : n - ∑ i ∈ I, (Q i).card ≤ (Q d).card := by omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hr
    let J : Finset (Fin k ⊕ Fin m) :=
      I.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ D.map ⟨Sum.inr, Sum.inr_injective⟩
    let parts : Fin k ⊕ Fin m → Finset (Fin m) := Sum.elim Q ({·})
    have hmem_J : ∀ a ∈ J, (∃ i ∈ I, a = Sum.inl i) ∨ (∃ u ∈ D, a = Sum.inr u) := fun a ha ↦ by
      simp only [J, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at ha
      rcases ha with ⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
    have hJ_bi : J.biUnion parts = I.biUnion Q ∪ D := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_union]; constructor
      · rintro ⟨a, ha, hxa⟩
        rcases hmem_J a ha with ⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inl ⟨i, hi, hxa⟩
        · simp only [parts, Sum.elim_inr, Finset.mem_singleton] at hxa; exact Or.inr (hxa ▸ hu)
      · rintro (⟨i, hi, hxi⟩ | hxD)
        · exact ⟨Sum.inl i, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩), hxi⟩
        · exact ⟨Sum.inr x, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, hxD, rfl⟩),
            Finset.mem_singleton_self x⟩
    have hdisj_ID : Disjoint (I.biUnion Q) D := Finset.disjoint_left.mpr fun x hxI hxD ↦ by
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxI
      exact Finset.disjoint_left.mp (hQ_disj (Finset.mem_erase.mp hi).1) hxi (hDsub hxD)
    have hJ_card : (J.biUnion parts).card = n := by
      rw [hJ_bi, Finset.card_union_of_disjoint hdisj_ID, Finset.card_biUnion hI_disj, hDcard]; omega
    have hadj : ∀ ⦃a b : Fin k ⊕ Fin m⦄, a ∈ J → b ∈ J → a ≠ b →
        (C.labelGraph d).IsCompleteBetween (parts a : Set (Fin m)) (parts b : Set (Fin m)) := by
      intro a b ha hb hab x hx y hy
      rcases hmem_J a ha with ⟨i, hi, rfl⟩ | ⟨u, hu, rfl⟩ <;>
        rcases hmem_J b hb with ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
      · have hij : i ≠ j := fun h ↦ hab (congrArg Sum.inl h)
        exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
          ⟨fun h ↦ Finset.disjoint_left.mp (hQ_disj hij) hx (h ▸ hy), hPcross _ i j hij hx hy⟩
      · simp only [parts, Sum.elim_inr, Finset.mem_coe, Finset.mem_singleton] at hy
        have hid : i ≠ d := (Finset.mem_erase.mp hi).1
        exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
          ⟨fun h ↦ Finset.disjoint_left.mp (hQ_disj hid) hx (h ▸ hy ▸ hDsub hw),
            hPcross _ i d hid hx (hy ▸ hDsub hw)⟩
      · simp only [parts, Sum.elim_inr, Finset.mem_coe, Finset.mem_singleton] at hx
        have hjd : d ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
          ⟨fun h ↦ Finset.disjoint_left.mp (hQ_disj hjd) (hx ▸ hDsub hu) (h ▸ hy),
            hPcross _ d j hjd (hx ▸ hDsub hu) hy⟩
      · simp only [parts, Sum.elim_inr, Finset.mem_coe, Finset.mem_singleton] at hx hy
        exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
          ⟨fun h ↦ hab (congrArg Sum.inr (hx.symm.trans (h.trans hy))),
            (hPwithin _ d (hx ▸ hDsub hu) (hy ▸ hDsub hw)).elim id id⟩
    have hcomp : ∀ a ∈ J, ℓ ≤ (J.biUnion parts).card - (parts a).card := fun a ha ↦ by
      rw [hJ_card]; rcases hmem_J a ha with ⟨i, hi, rfl⟩ | ⟨_, _, rfl⟩
      · have hge : 2 * (k - 2) ≤ ∑ j ∈ I.erase i, (Q j).card := by
          have h1 : ∑ _j ∈ I.erase i, 2 ≤ ∑ j ∈ I.erase i, (Q j).card :=
            Finset.sum_le_sum fun j hj ↦ hQ_two j (Finset.mem_of_mem_erase hj)
          rwa [Finset.sum_const, Finset.card_erase_of_mem hi, hIcard, smul_eq_mul, mul_comm] at h1
        have hsplit := Finset.add_sum_erase I (fun j ↦ (Q j).card) hi
        dsimp only [parts, Sum.elim_inl]; omega
      · simp only [parts, Sum.elim_inr, Finset.card_singleton]; omega
    exact ⟨d, J.biUnion parts, hJ_card,
      isVertexConnected_induce_multipartite J parts hadj (by omega) hcomp⟩
  · push Not at hsum_le
    let cap : Fin k → ℕ := fun i ↦ min (n - ℓ) (Q i).card
    have hcap_sum : n ≤ ∑ i ∈ I, cap i := by
      by_cases hex : ∃ i₀ ∈ I, n - ℓ < (Q i₀).card
      · obtain ⟨i₀, hi₀, hbig⟩ := hex
        have hci0 : cap i₀ = n - ℓ := min_eq_left hbig.le
        have hrest : 2 * (k - 2) ≤ ∑ j ∈ I.erase i₀, cap j := by
          have h1 : ∑ _j ∈ I.erase i₀, 2 ≤ ∑ j ∈ I.erase i₀, cap j :=
            Finset.sum_le_sum fun j hj ↦
              le_min (by omega) (hQ_two j (Finset.mem_of_mem_erase hj))
          rwa [Finset.sum_const, Finset.card_erase_of_mem hi₀, hIcard, smul_eq_mul, mul_comm] at h1
        have hsplit := Finset.add_sum_erase I cap hi₀; omega
      · push Not at hex
        have hcon : ∑ i ∈ I, cap i = ∑ i ∈ I, (Q i).card :=
          Finset.sum_congr rfl fun i hi ↦ min_eq_right (hex i hi)
        omega
    have hex_T : ∀ i ∈ I, ∃ T : Finset (Fin m), T ⊆ Q i ∧ T.card = cap i := fun i _ ↦
      Finset.exists_subset_card_eq (Nat.min_le_right _ _)
    let T : Fin k → Finset (Fin m) := fun i ↦ if hi : i ∈ I then (hex_T i hi).choose else ∅
    have hT_sub : ∀ i ∈ I, T i ⊆ Q i := fun i hi ↦ by
      simp only [T, hi, dite_true]; exact (hex_T i hi).choose_spec.1
    have hT_card : ∀ i ∈ I, (T i).card = cap i := fun i hi ↦ by
      simp only [T, hi, dite_true]; exact (hex_T i hi).choose_spec.2
    have hT_disj : (I : Set (Fin k)).PairwiseDisjoint T := fun i hi j hj hij ↦
      (hQ_disj hij).mono (hT_sub i hi) (hT_sub j hj)
    have hT_sum : n ≤ (I.biUnion T).card := by
      rw [Finset.card_biUnion hT_disj, Finset.sum_congr rfl fun i hi ↦ hT_card i hi]
      exact hcap_sum
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hT_sum
    let R : Fin k → Finset (Fin m) := fun i ↦ S ∩ T i
    have hR_bi : I.biUnion R = S := by
      ext x; simp only [R, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, hxS, _⟩; exact hxS
      · intro hxS; obtain ⟨i, hi, hxT⟩ := Finset.mem_biUnion.mp (hST hxS); exact ⟨i, hi, hxS, hxT⟩
    have hadj : ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j →
        (C.labelGraph d).IsCompleteBetween (R i : Set (Fin m)) (R j : Set (Fin m)) := by
      intro i j hi hj hij x hx y hy
      have hxQ := hT_sub i hi (Finset.mem_inter.mp hx).2
      have hyQ := hT_sub j hj (Finset.mem_inter.mp hy).2
      exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
        ⟨fun h ↦ Finset.disjoint_left.mp (hQ_disj hij) hxQ (h ▸ hyQ), hPcross _ i j hij hxQ hyQ⟩
    have hcomp : ∀ i ∈ I, ℓ ≤ (I.biUnion R).card - (R i).card := fun i hi ↦ by
      rw [hR_bi, hScard]
      have hle : (R i).card ≤ n - ℓ :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          ((hT_card i hi).symm ▸ Nat.min_le_left _ _)
      omega
    exact ⟨d, S, hScard, by
      rw [← hR_bi]
      exact isVertexConnected_induce_multipartite I R hadj (by rw [hR_bi, hScard]; omega) hcomp⟩

end Papers.arxiv_2601_13944
