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
public import Papers.arxiv_2601_13944.RainbowStarStructure

import Mathlib.Data.Set.Card

/-!
# Structural Classification of Rainbow $P_5$-Free Edge-Colorings: Base Cases and Templates

Forward rainbow-$P_5$-freeness criteria for each Thomason–Wagner (2007) template `(a)–(f)`,
together with the `|V| = 5` base case (`rainbow_pathGraph_five_structure_card_five`) of
Theorem 1.2. The inductive proof for `|V| ≥ 5`, full
`rainbow_pathGraph_five_structure`, exact-$k$ specializations, and connectivity extraction lemmas
are formalized in `Papers/arxiv_2601_13944/RainbowP5Induction.lean`. All results are proved strictly
under standard Lean axioms.

## Main declarations

- Forward rainbow-$P_5$-freeness criteria:
  `not_hasRainbowCopy_pathGraph_five_of_card_le_four`,
  `not_hasRainbowCopy_pathGraph_five_of_ncard_range_le_three`,
  `not_hasRainbowCopy_pathGraph_five_of_isDominantColor`,
  `not_hasRainbowCopy_pathGraph_five_of_isDominantColorPartition`,
  `not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic`,
  `not_hasRainbowCopy_pathGraph_five_of_isP5TypeD`,
  `not_hasRainbowCopy_pathGraph_five_of_isP5TypeE`, and
  `not_hasRainbowCopy_pathGraph_five_of_isP5TypeF`.
- Base case `|V| = 5` of `\label{Thm:P_5}`:
  `rainbow_pathGraph_five_structure_card_five`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944v1`):
- Section 1, `\label{Thm:P_5}` (lines 119–135): forward template criteria and the `n = 5` base
  case `rainbow_pathGraph_five_structure_card_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Forward Rainbow-$P_5$-Freeness Criteria -/

section ForwardP5

variable {V K : Type*}

private lemma topGet_symm (C : SimpleGraph.TopEdgeLabeling V K) {x y : V} (h : x ≠ y) :
    C.get x y h = C.get y x h.symm :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma nodup3_mk {α : Type*} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    [x, y, z].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨hxy, hxz⟩, hyz, fun h ↦ h⟩

private lemma nodup4_mk {α : Type*} {w x y z : α}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    [w, x, y, z].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨hwx, hwy, hwz⟩, ⟨hxy, hxz⟩, hyz, fun h ↦ h⟩

private lemma nodup5_mk {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, fun h ↦ h⟩

private def pEdge (v₀ v₁ v₂ v₃ v₄ : V) : Fin 4 → Sym2 V
  | 0 => s(v₀, v₁)
  | 1 => s(v₁, v₂)
  | 2 => s(v₂, v₃)
  | 3 => s(v₃, v₄)

private lemma pEdge_eq_pair {v : Fin 5 → V}
    (i : Fin 4) {x y : V} (h : pEdge (v 0) (v 1) (v 2) (v 3) (v 4) i = s(x, y)) :
    ∃ p q : Fin 5, v p = x ∧ v q = y ∧ (SimpleGraph.pathGraph 5).Adj p q := by
  have helper : ∀ {a b : Fin 5}, s(v a, v b) = s(x, y) →
      (SimpleGraph.pathGraph 5).Adj a b →
      ∃ p q : Fin 5, v p = x ∧ v q = y ∧ (SimpleGraph.pathGraph 5).Adj p q := by
    intro a b heq hadj
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, rfl, rfl, hadj⟩
    · exact ⟨b, a, rfl, rfl, hadj.symm⟩
  fin_cases i <;> dsimp only [pEdge] at h
  · exact helper h (by decide)
  · exact helper h (by decide)
  · exact helper h (by decide)
  · exact helper h (by decide)

private lemma mem_pEdge_index {v : Fin 5 → V}
    {u : V} {i : Fin 4} (h : u ∈ pEdge (v 0) (v 1) (v 2) (v 3) (v 4) i) :
    ∃ p : Fin 5, v p = u ∧ (p = i.castSucc ∨ p = i.succ) := by
  fin_cases i <;> dsimp only [pEdge] at h <;> rcases Sym2.mem_iff.mp h with rfl | rfl
  · exact ⟨0, rfl, Or.inl rfl⟩
  · exact ⟨1, rfl, Or.inr rfl⟩
  · exact ⟨1, rfl, Or.inl rfl⟩
  · exact ⟨2, rfl, Or.inr rfl⟩
  · exact ⟨2, rfl, Or.inl rfl⟩
  · exact ⟨3, rfl, Or.inr rfl⟩
  · exact ⟨3, rfl, Or.inl rfl⟩
  · exact ⟨4, rfl, Or.inr rfl⟩

private lemma nodup5_to_fin_inj {v₀ v₁ v₂ v₃ v₄ : V} (hn : [v₀, v₁, v₂, v₃, v₄].Nodup) :
    Function.Injective (![v₀, v₁, v₂, v₃, v₄] : Fin 5 → V) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  rcases hn with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact absurd hij (by tauto)

private lemma path_not_three_edges_mem_vertex {v₀ v₁ v₂ v₃ v₄ : V}
    (hn : [v₀, v₁, v₂, v₃, v₄].Nodup) (u : V)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (u ∈ pEdge v₀ v₁ v₂ v₃ v₄ i ∧ u ∈ pEdge v₀ v₁ v₂ v₃ v₄ j ∧
      u ∈ pEdge v₀ v₁ v₂ v₃ v₄ k) := by
  let v : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hv := nodup5_to_fin_inj hn
  rintro ⟨hi, hj, hk⟩
  obtain ⟨p0, hp0, hip⟩ := mem_pEdge_index (v := v) hi
  obtain ⟨p1, hp1, hjp⟩ := mem_pEdge_index (v := v) hj
  obtain ⟨p2, hp2, hkp⟩ := mem_pEdge_index (v := v) hk
  rw [hv (hp1.trans hp0.symm)] at hjp
  rw [hv (hp2.trans hp0.symm)] at hkp
  clear hp0 hp1 hp2 hi hj hk hn
  revert p0 i j k hij hik hjk hip hjp hkp; decide

private lemma path_not_triangle {v₀ v₁ v₂ v₃ v₄ : V}
    (hn : [v₀, v₁, v₂, v₃, v₄].Nodup) {a b c : V} (i j k : Fin 4) :
    ¬ (pEdge v₀ v₁ v₂ v₃ v₄ i = s(a, b) ∧ pEdge v₀ v₁ v₂ v₃ v₄ j = s(a, c) ∧
      pEdge v₀ v₁ v₂ v₃ v₄ k = s(b, c)) := by
  let v : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hv := nodup5_to_fin_inj hn
  rintro ⟨hi, hj, hk⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := pEdge_eq_pair (v := v) i hi
  obtain ⟨p', r, hp', hr, hpr⟩ := pEdge_eq_pair (v := v) j hj
  obtain ⟨q', r', hq', hr', hqr⟩ := pEdge_eq_pair (v := v) k hk
  rw [hv (hp'.trans hp.symm)] at hpr
  rw [hv (hq'.trans hq.symm), hv (hr'.trans hr.symm)] at hqr
  clear hp hq hr hp' hq' hr' hi hj hk hn hv v
  revert p q r hpq hpr hqr; decide

/-- Any edge-coloring of a complete graph on at most `4` vertices avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_card_le_four [Fintype V]
    {C : SimpleGraph.TopEdgeLabeling V K} (hV : Fintype.card V ≤ 4) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C :=
  not_hasRainbowCopy_of_card_lt_card (by rw [Fintype.card_fin]; omega)

/-- Any edge-coloring of a complete graph using at most `3` colors avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_ncard_range_le_three
    {C : SimpleGraph.TopEdgeLabeling V K} (hfin : (Set.range C).Finite)
    (h : (Set.range C).ncard ≤ 3) : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [hasRainbowCopy_pathGraph_five_iff]
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, _, hcol⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hcol
  rcases hcol with ⟨⟨c01, c02, c03⟩, ⟨c12, c13⟩, c23, _⟩
  let S : Set K :=
    {C.get v₀ v₁ h01, C.get v₁ v₂ h12, C.get v₂ v₃ h23, C.get v₃ v₄ h34}
  have hsub : S ⊆ Set.range C := by
    rintro x (rfl | rfl | rfl | rfl) <;> exact ⟨⟨_, _⟩, rfl⟩
  have hcard : S.ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [c01, c02, c03]),
      Set.ncard_insert_of_notMem (by simp [c12, c13]),
      Set.ncard_insert_of_notMem (by simp [c23]), Set.ncard_singleton]
  have hle := hcard ▸ Set.ncard_le_ncard hsub hfin
  omega

/-- If `C` admits a dominant color `d`, then `C` avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isDominantColor
    {C : SimpleGraph.TopEdgeLabeling V K} {d : K} (h : IsDominantColor C d) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [isDominantColor_iff] at h
  rw [hasRainbowCopy_pathGraph_five_iff]
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, _, hcol⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hcol
  rcases hcol with ⟨⟨c01, c02, c03⟩, ⟨c12, c13⟩, c23, _⟩
  by_cases hd0 : C.get v₀ v₁ h01 = d
  · have h1d : C.get v₂ v₁ h12.symm ≠ d := fun h' ↦
      c01 (hd0.trans ((topGet_symm C h12).trans h').symm)
    have h2d : C.get v₂ v₃ h23 ≠ d := fun h' ↦ c02 (hd0.trans h'.symm)
    exact c12 ((topGet_symm C h12).trans (h v₂ v₁ v₃ h12.symm h23 h1d h2d))
  · by_cases hd1 : C.get v₁ v₂ h12 = d
    · have h2d : C.get v₃ v₂ h23.symm ≠ d := fun h' ↦
        c12 (hd1.trans ((topGet_symm C h23).trans h').symm)
      have h3d : C.get v₃ v₄ h34 ≠ d := fun h' ↦ c13 (hd1.trans h'.symm)
      exact c23 ((topGet_symm C h23).trans (h v₃ v₂ v₄ h23.symm h34 h2d h3d))
    · have h0d : C.get v₁ v₀ h01.symm ≠ d := fun h' ↦
        hd0 ((topGet_symm C h01).trans h')
      exact c01 ((topGet_symm C h01).trans (h v₁ v₀ v₂ h01.symm h12 h0d hd1))

/-- If `C` admits a dominant-color partition for `d`, then `C` avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isDominantColorPartition
    {C : SimpleGraph.TopEdgeLabeling V K} {d : K} (h : IsDominantColorPartition C d) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C :=
  not_hasRainbowCopy_pathGraph_five_of_isDominantColor
    ((isDominantColorPartition_iff_isDominantColor C d).mp h)

/-- If `C` is nearly monochromatic (`IsNearlyMonochromatic C`), then `C` avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic
    {C : SimpleGraph.TopEdgeLabeling V K} (h : IsNearlyMonochromatic C) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [isNearlyMonochromatic_iff] at h
  obtain ⟨a, c₁, hc⟩ := h
  rw [hasRainbowCopy_pathGraph_five_iff]
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12, h23, h34, hnodup, hcol⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup hcol
  rcases hnodup with ⟨⟨h01', h02, h03, h04⟩, ⟨h12', h13, h14⟩, ⟨h23', h24⟩, h34', _⟩
  rcases hcol with ⟨⟨c01, c02, c03⟩, ⟨c12, c13⟩, c23, _⟩
  by_cases ha0 : v₀ = a
  · subst ha0
    exact c23 ((hc h23 (Ne.symm h02) (Ne.symm h03)).trans
      (hc h34 (Ne.symm h03) (Ne.symm h04)).symm)
  · by_cases ha1 : v₁ = a
    · subst ha1
      exact c23 ((hc h23 (Ne.symm h12') (Ne.symm h13)).trans
        (hc h34 (Ne.symm h13) (Ne.symm h14)).symm)
    · by_cases ha2 : v₂ = a
      · subst ha2
        exact c03 ((hc h01 ha0 ha1).trans (hc h34 (Ne.symm h23') (Ne.symm h24)).symm)
      · exact c01 ((hc h01 ha0 ha1).trans (hc h12 ha1 ha2).symm)

private lemma exists_four_col_mem {c₁ c₂ c₃ c₄ : K} {col : Fin 4 → K}
    (hcol_inj : Function.Injective col)
    (hall : ∀ i : Fin 4, col i ∈ ({c₁, c₂, c₃, c₄} : Set K))
    (target : K) (ht : target ∈ ({c₁, c₂, c₃, c₄} : Set K)) :
    ∃ i : Fin 4, col i = target := by
  by_contra! hnot
  have himg : Set.range col ⊆ ({c₁, c₂, c₃, c₄} : Set K) \ {target} := by
    rintro _ ⟨i, rfl⟩; exact ⟨hall i, hnot i⟩
  have h4 : (Set.range col).ncard = 4 := by
    rw [Set.ncard_range_of_injective hcol_inj, Nat.card_fin]
  have h3 : (({c₁, c₂, c₃, c₄} : Set K) \ {target}).ncard ≤ 3 := by
    have h4' : ({c₁, c₂, c₃, c₄} : Set K).ncard ≤ 4 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
          ((Set.ncard_insert_le _ _).trans (by simp)))))
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ht) (by simp), Set.ncard_singleton]; omega
  have hle := Set.ncard_le_ncard himg (by simp); omega

private lemma nodup4_to_fin_inj {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (hn : [x₀, x₁, x₂, x₃].Nodup) :
    Function.Injective (![x₀, x₁, x₂, x₃] : Fin 4 → α) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  rcases hn with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact absurd hij (by tauto)

private lemma p5_three_col_indices {v₀ v₁ v₂ v₃ v₄ : V} {h01 : v₀ ≠ v₁} {h12' : v₁ ≠ v₂}
    {h23' : v₂ ≠ v₃} {h34' : v₃ ≠ v₄} {c₁ c₂ c₃ c₄ : K} {C : SimpleGraph.TopEdgeLabeling V K}
    (hcnod : [c₁, c₂, c₃, c₄].Nodup) (hcol : [C.get v₀ v₁ h01, C.get v₁ v₂ h12',
      C.get v₂ v₃ h23', C.get v₃ v₄ h34'].Nodup)
    (hall : ∀ ⦃x y : V⦄ (h : x ≠ y), C.get x y h ∈ ({c₁, c₂, c₃, c₄} : Set K)) :
    ∃ i₂ i₃ i₄ : Fin 4, i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ ∧
      ![C.get v₀ v₁ h01, C.get v₁ v₂ h12', C.get v₂ v₃ h23', C.get v₃ v₄ h34'] i₂ = c₂ ∧
      ![C.get v₀ v₁ h01, C.get v₁ v₂ h12', C.get v₂ v₃ h23', C.get v₃ v₄ h34'] i₃ = c₃ ∧
      ![C.get v₀ v₁ h01, C.get v₁ v₂ h12', C.get v₂ v₃ h23', C.get v₃ v₄ h34'] i₄ = c₄ := by
  let col : Fin 4 → K :=
    ![C.get v₀ v₁ h01, C.get v₁ v₂ h12', C.get v₂ v₃ h23', C.get v₃ v₄ h34']
  have hcol_inj := nodup4_to_fin_inj hcol
  have hcol_mem : ∀ i : Fin 4, col i ∈ ({c₁, c₂, c₃, c₄} : Set K) := fun i ↦ by
    fin_cases i <;> [exact hall h01; exact hall h12'; exact hall h23'; exact hall h34']
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hcnod
  rcases hcnod with ⟨⟨_, _, _⟩, ⟨h23, h24⟩, h34, _⟩
  obtain ⟨i₂, hi₂⟩ := exists_four_col_mem hcol_inj hcol_mem c₂ (by simp)
  obtain ⟨i₃, hi₃⟩ := exists_four_col_mem hcol_inj hcol_mem c₃ (by simp)
  obtain ⟨i₄, hi₄⟩ := exists_four_col_mem hcol_inj hcol_mem c₄ (by simp)
  exact ⟨i₂, i₃, i₄, fun h ↦ h23 (hi₂.symm.trans (h ▸ hi₃)),
    fun h ↦ h24 (hi₂.symm.trans (h ▸ hi₄)), fun h ↦ h34 (hi₃.symm.trans (h ▸ hi₄)),
    hi₂, hi₃, hi₄⟩

/-- Any coloring satisfying Thomason–Wagner case `(d)` (`IsP5TypeD C`) avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isP5TypeD
    {C : SimpleGraph.TopEdgeLabeling V K} (h : IsP5TypeD C) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [isP5TypeD_iff] at h
  obtain ⟨a, b, c, c₁, c₂, c₃, c₄, _, hcnod, hc2, hc3, _, hc4, hall⟩ := h
  rw [hasRainbowCopy_pathGraph_five_iff]
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12', h23', h34', hnod, hcol⟩
  obtain ⟨i₂, i₃, i₄, hij23, hij24, hij34, hi₂, hi₃, hi₄⟩ :=
    p5_three_col_indices hcnod hcol hall
  have he2 : pEdge v₀ v₁ v₂ v₃ v₄ i₂ = s(a, b) := by
    fin_cases i₂ <;> exact (hc2 _).mp hi₂
  have he3 : pEdge v₀ v₁ v₂ v₃ v₄ i₃ = s(a, c) := by
    fin_cases i₃ <;> exact (hc3 _).mp hi₃
  have he4_aux : ∀ {x y : V} (h : x ≠ y), C.get x y h = c₄ →
      s(x, y) = s(b, c) ∨ a ∈ s(x, y) := fun {x y} h hc ↦ by
    rcases hc4 h hc with hbc | rfl | rfl
    · exact Or.inl hbc
    · exact Or.inr (Sym2.mem_mk_left x y)
    · exact Or.inr (Sym2.mem_mk_right x y)
  have he4 : pEdge v₀ v₁ v₂ v₃ v₄ i₄ = s(b, c) ∨ a ∈ pEdge v₀ v₁ v₂ v₃ v₄ i₄ := by
    fin_cases i₄ <;> exact he4_aux _ hi₄
  rcases he4 with hbc | ha4
  · exact path_not_triangle hnod i₂ i₃ i₄ ⟨he2, he3, hbc⟩
  · exact path_not_three_edges_mem_vertex hnod a i₂ i₃ i₄ hij23 hij24 hij34
      ⟨he2 ▸ Sym2.mem_mk_left a b, he3 ▸ Sym2.mem_mk_left a c, ha4⟩

/-- Any coloring satisfying Thomason–Wagner case `(e)` (`IsP5TypeE C`) avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isP5TypeE
    {C : SimpleGraph.TopEdgeLabeling V K} (h : IsP5TypeE C) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [isP5TypeE_iff] at h
  obtain ⟨a, b, c, d, c₁, c₂, c₃, c₄, _, hcnod, _, hc2, hc3, hc4, hall⟩ := h
  rw [hasRainbowCopy_pathGraph_five_iff]
  rintro ⟨v₀, v₁, v₂, v₃, v₄, h01, h12', h23', h34', hnod, hcol⟩
  obtain ⟨i₂, i₃, i₄, hij23, hij24, hij34, hi₂, hi₃, hi₄⟩ :=
    p5_three_col_indices hcnod hcol hall
  have he2 : pEdge v₀ v₁ v₂ v₃ v₄ i₂ = s(a, b) ∨ pEdge v₀ v₁ v₂ v₃ v₄ i₂ = s(c, d) := by
    fin_cases i₂ <;> exact hc2 _ hi₂
  have he3 : pEdge v₀ v₁ v₂ v₃ v₄ i₃ = s(a, c) ∨ pEdge v₀ v₁ v₂ v₃ v₄ i₃ = s(b, d) := by
    fin_cases i₃ <;> exact (hc3 _).mp hi₃
  have he4 : pEdge v₀ v₁ v₂ v₃ v₄ i₄ = s(a, d) ∨ pEdge v₀ v₁ v₂ v₃ v₄ i₄ = s(b, c) := by
    fin_cases i₄ <;> exact (hc4 _).mp hi₄
  rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3 <;> rcases he4 with h4 | h4
  · exact path_not_three_edges_mem_vertex hnod a i₂ i₃ i₄ hij23 hij24 hij34
      ⟨h2 ▸ Sym2.mem_mk_left a b, h3 ▸ Sym2.mem_mk_left a c, h4 ▸ Sym2.mem_mk_left a d⟩
  · exact path_not_triangle hnod i₂ i₃ i₄ ⟨h2, h3, h4⟩
  · exact path_not_triangle hnod i₂ i₄ i₃ ⟨h2, h4, h3⟩
  · exact path_not_three_edges_mem_vertex hnod b i₂ i₃ i₄ hij23 hij24 hij34
      ⟨h2 ▸ Sym2.mem_mk_right a b, h3 ▸ Sym2.mem_mk_left b d, h4 ▸ Sym2.mem_mk_left b c⟩
  · exact path_not_triangle hnod i₃ i₄ i₂ ⟨h3, h4, h2⟩
  · exact path_not_three_edges_mem_vertex hnod c i₂ i₃ i₄ hij23 hij24 hij34
      ⟨h2 ▸ Sym2.mem_mk_left c d, h3 ▸ Sym2.mem_mk_right a c, h4 ▸ Sym2.mem_mk_right b c⟩
  · exact path_not_three_edges_mem_vertex hnod d i₂ i₃ i₄ hij23 hij24 hij34
      ⟨h2 ▸ Sym2.mem_mk_right c d, h3 ▸ Sym2.mem_mk_right b d, h4 ▸ Sym2.mem_mk_right a d⟩
  · exact path_not_triangle hnod i₄ i₃ i₂ ⟨h4, h3, h2⟩

private def typeFCol (p q : Fin 5) : Fin 4 :=
  match p.1, q.1 with
  | 0, 3 | 3, 0 | 0, 4 | 4, 0 | 1, 2 | 2, 1 => 0
  | 1, 3 | 3, 1 | 1, 4 | 4, 1 | 0, 2 | 2, 0 => 1
  | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 0, 1 | 1, 0 => 2
  | _, _ => 3

private lemma typeFCol_no_rainbow (p₀ p₁ p₂ p₃ p₄ : Fin 5)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃) (h04 : p₀ ≠ p₄)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄) :
    typeFCol p₀ p₁ = typeFCol p₁ p₂ ∨ typeFCol p₀ p₁ = typeFCol p₂ p₃ ∨
      typeFCol p₀ p₁ = typeFCol p₃ p₄ ∨ typeFCol p₁ p₂ = typeFCol p₂ p₃ ∨
      typeFCol p₁ p₂ = typeFCol p₃ p₄ ∨ typeFCol p₂ p₃ = typeFCol p₃ p₄ := by
  revert p₀ p₁ p₂ p₃ p₄ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34; decide

/-- Any coloring satisfying Thomason–Wagner case `(f)` (`IsP5TypeF C`) avoids a rainbow copy of
`SimpleGraph.pathGraph 5`. -/
theorem not_hasRainbowCopy_pathGraph_five_of_isP5TypeF
    {C : SimpleGraph.TopEdgeLabeling V K} (h : IsP5TypeF C) :
    ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [isP5TypeF_iff] at h
  obtain ⟨a, b, c, d, e, c₁, c₂, c₃, c₄, hvnod, _, hcov, hc1, hc2, hc3, hc4⟩ := h
  let u : Fin 5 → V := ![a, b, c, d, e]
  have hu := nodup5_to_fin_inj hvnod
  have hucov : ∀ x : V, ∃ p : Fin 5, u p = x := fun x ↦ by
    rcases hcov x with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  let g : Fin 4 → K := ![c₁, c₂, c₃, c₄]
  have hg : ∀ (p q : Fin 5) (hpq : p ≠ q),
      C.get (u p) (u q) (hu.ne hpq) = g (typeFCol p q) := fun p q hpq ↦ by
    fin_cases p <;> fin_cases q
    all_goals first
      | exact absurd rfl hpq
      | exact (hc1 _).mpr (by simp [u, Sym2.eq_swap])
      | exact (hc2 _).mpr (by simp [u, Sym2.eq_swap])
      | exact (hc3 _).mpr (by simp [u, Sym2.eq_swap])
      | exact (hc4 _).mpr (by simp [u, Sym2.eq_swap])
  rw [hasRainbowCopy_pathGraph_five_iff_fin]
  rintro ⟨v, hv, hcol⟩
  choose p hp using fun i ↦ hucov (v i)
  have hpinj : Function.Injective p := fun i j hij ↦ hv ((hp i).symm.trans (hij ▸ hp j))
  have hget (i : Fin 4) :
      C.get (v i.castSucc) (v i.succ) (hv.ne i.castSucc_lt_succ.ne) =
        g (typeFCol (p i.castSucc) (p i.succ)) := by
    have h2 : C.get (v i.castSucc) (v i.succ) (hv.ne i.castSucc_lt_succ.ne) =
        C.get (u (p i.castSucc)) (u (p i.succ)) (hu.ne (hpinj.ne i.castSucc_lt_succ.ne)) :=
      congrArg C (Subtype.ext (by
        change s(v i.castSucc, v i.succ) = s(u (p i.castSucc), u (p i.succ))
        rw [hp, hp]))
    exact h2.trans (hg _ _ (hpinj.ne i.castSucc_lt_succ.ne))
  have hc (i j : Fin 4) (hij : i ≠ j) :
      typeFCol (p i.castSucc) (p i.succ) ≠ typeFCol (p j.castSucc) (p j.succ) := fun heq ↦
    hij (hcol ((hget i).trans ((congrArg g heq).trans (hget j).symm)))
  rcases typeFCol_no_rainbow (p 0) (p 1) (p 2) (p 3) (p 4)
      (hpinj.ne (by decide)) (hpinj.ne (by decide)) (hpinj.ne (by decide)) (hpinj.ne (by decide))
      (hpinj.ne (by decide)) (hpinj.ne (by decide)) (hpinj.ne (by decide)) (hpinj.ne (by decide))
      (hpinj.ne (by decide)) (hpinj.ne (by decide)) with h | h | h | h | h | h <;>
    first
    | exact hc 0 1 (by decide) h | exact hc 0 2 (by decide) h | exact hc 0 3 (by decide) h
    | exact hc 1 2 (by decide) h | exact hc 1 3 (by decide) h | exact hc 2 3 (by decide) h

end ForwardP5

/-! ### 2. Thomason–Wagner Structural Classification -/

section StructureProof

variable {V K : Type*}

private def HasRainbowP4 (C : SimpleGraph.TopEdgeLabeling V K) : Prop :=
  ∃ (a b c d : V) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d),
    [a, b, c, d].Nodup ∧ [C.get a b hab, C.get b c hbc, C.get c d hcd].Nodup

private lemma not_nodup_p4 {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowP4 C) {a b c d : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hn : [a, b, c, d].Nodup) :
    ¬ [C.get a b hab, C.get b c hbc, C.get c d hcd].Nodup :=
  fun hcol ↦ hno ⟨a, b, c, d, hab, hbc, hcd, hn, hcol⟩

private lemma p4_mem0 {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowP4 C) {v₀ v₁ v₂ v₃ : V} (hn : [v₀, v₁, v₂, v₃].Nodup)
    (h01 : v₀ ≠ v₁) {h12 : v₁ ≠ v₂} {h23 : v₂ ≠ v₃} {x y : K} (hxy : x ≠ y)
    (hc1 : C.get v₁ v₂ h12 = x) (hc2 : C.get v₂ v₃ h23 = y) :
    C.get v₀ v₁ h01 = x ∨ C.get v₀ v₁ h01 = y := by
  by_contra! hnot
  refine not_nodup_p4 hno h01 h12 h23 hn ?_
  rw [hc1, hc2]; exact nodup3_mk hnot.1 hnot.2 hxy

private lemma p5_fin_mem {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) {i₀ i₁ i₂ i₃ i₄ : Fin 5}
    (hp : [i₀, i₁, i₂, i₃, i₄].Nodup := by decide) :
    ∀ {h01 : v i₀ ≠ v i₁} {h12 : v i₁ ≠ v i₂} {h23 : v i₂ ≠ v i₃} {h34 : v i₃ ≠ v i₄},
      ¬ [C.get (v i₀) (v i₁) h01, C.get (v i₁) (v i₂) h12,
         C.get (v i₂) (v i₃) h23, C.get (v i₃) (v i₄) h34].Nodup := by
  intro h01 h12 h23 h34 hcol
  exact hno ((hasRainbowCopy_pathGraph_five_iff C).mpr
    ⟨v i₀, v i₁, v i₂, v i₃, v i₄, h01, h12, h23, h34, (List.nodup_map_iff hv).mpr hp, hcol⟩)

private lemma mem_three_of_not_nodup4 {α : Type*} {w x y z : α}
    (h : ¬ [w, x, y, z].Nodup) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    w = x ∨ w = y ∨ w = z := by
  by_contra! hnot; exact h (nodup4_mk hnot.1 hnot.2.1 hnot.2.2 hxy hxz hyz)

private lemma p5_fin_edge0 {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) (i₀ i₁ i₂ i₃ i₄ : Fin 5)
    (hp : [i₀, i₁, i₂, i₃, i₄].Nodup := by decide)
    {h12 : v i₁ ≠ v i₂} {h23 : v i₂ ≠ v i₃} {h34 : v i₃ ≠ v i₄}
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc1 : C.get (v i₁) (v i₂) h12 = x) (hc2 : C.get (v i₂) (v i₃) h23 = y)
    (hc3 : C.get (v i₃) (v i₄) h34 = z)
    (h01 : v i₀ ≠ v i₁ := hv.ne (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hp; exact hp.1.1)) :
    C.get (v i₀) (v i₁) h01 = x ∨ C.get (v i₀) (v i₁) h01 = y ∨
      C.get (v i₀) (v i₁) h01 = z := by
  have h := p5_fin_mem hno hv hp (h01 := h01) (h12 := h12) (h23 := h23) (h34 := h34)
  rw [hc1, hc2, hc3] at h; exact mem_three_of_not_nodup4 h hxy hxz hyz

private lemma p5_fin_edge2 {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) (i₀ i₁ i₂ i₃ i₄ : Fin 5)
    (hp : [i₀, i₁, i₂, i₃, i₄].Nodup := by decide)
    {h01 : v i₀ ≠ v i₁} {h12 : v i₁ ≠ v i₂} {h34 : v i₃ ≠ v i₄}
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc0 : C.get (v i₀) (v i₁) h01 = x) (hc1 : C.get (v i₁) (v i₂) h12 = y)
    (hc3 : C.get (v i₃) (v i₄) h34 = z)
    (h23 : v i₂ ≠ v i₃ := hv.ne (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hp; exact hp.2.2.1.1)) :
    C.get (v i₂) (v i₃) h23 = x ∨ C.get (v i₂) (v i₃) h23 = y ∨
      C.get (v i₂) (v i₃) h23 = z := by
  have h := p5_fin_mem hno hv hp (h01 := h01) (h12 := h12) (h23 := h23) (h34 := h34)
  rw [hc0, hc1, hc3] at h; by_contra! hnot
  exact h (nodup4_mk hxy hnot.1.symm hxz hnot.2.1.symm hyz hnot.2.2)

private lemma p5_fin_edge3 {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) (i₀ i₁ i₂ i₃ i₄ : Fin 5)
    (hp : [i₀, i₁, i₂, i₃, i₄].Nodup := by decide)
    {h01 : v i₀ ≠ v i₁} {h12 : v i₁ ≠ v i₂} {h23 : v i₂ ≠ v i₃}
    {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc0 : C.get (v i₀) (v i₁) h01 = x) (hc1 : C.get (v i₁) (v i₂) h12 = y)
    (hc2 : C.get (v i₂) (v i₃) h23 = z)
    (h34 : v i₃ ≠ v i₄ := hv.ne (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hp; exact hp.2.2.2.1.1)) :
    C.get (v i₃) (v i₄) h34 = x ∨ C.get (v i₃) (v i₄) h34 = y ∨
      C.get (v i₃) (v i₄) h34 = z := by
  have h := p5_fin_mem hno hv hp (h01 := h01) (h12 := h12) (h23 := h23) (h34 := h34)
  rw [hc0, hc1, hc2] at h; by_contra! hnot
  exact h (nodup4_mk hxy hxz hnot.1.symm hyz hnot.2.1.symm hnot.2.2.symm)

private lemma pair_eq_of_mem_pair {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowP4 C)
    {z a b c : V} {x y w : K} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hn1 : [z, a, b, c].Nodup) (hn2 : [z, a, c, b].Nodup)
    (hza : z ≠ a) {hab : a ≠ b} {hbc : b ≠ c} {hac : a ≠ c}
    (h1 : C.get a b hab = x) (h2 : C.get b c hbc = y) (h3 : C.get a c hac = w)
    (h4 : C.get c b hbc.symm = y) : C.get z a hza = y := by
  have ha1 := p4_mem0 hno hn1 hza hxy h1 h2
  have ha2 := p4_mem0 hno hn2 hza hyw.symm h3 h4
  rcases ha1 with h | h <;> rcases ha2 with h' | h'
  · exact absurd (h.symm.trans h') hxw
  · exact h'
  · exact h
  · exact h

private lemma not_rainbow_triangle_of_not_hasRainbowP4 [Fintype V]
    (hV : 5 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowP4 C)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ (C.get a b hab ≠ C.get b c hbc ∧ C.get a b hab ≠ C.get c a hca ∧
      C.get b c hbc ≠ C.get c a hca) := by
  classical
  rintro ⟨h12, h13, h23⟩
  set c₁ := C.get a b hab; set c₂ := C.get b c hbc; set c₃ := C.get c a hca
  have hrem : 2 ≤ (Finset.univ \ ({a, b, c} : Finset V)).card := by
    have hle1 : ({a, b, c} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hrem)
  have houtside : ∀ z ∈ Finset.univ \ ({a, b, c} : Finset V),
      ∃ (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c),
        C.get z a hza = c₂ ∧ C.get z b hzb = c₃ ∧ C.get z c hzc = c₁ := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hz
    rcases hz with ⟨hza, hzb, hzc⟩
    refine ⟨hza, hzb, hzc,
      pair_eq_of_mem_pair hno h12 h13 h23 (nodup4_mk hza hzb hzc hab hca.symm hbc)
        (nodup4_mk hza hzc hzb hca.symm hab hbc.symm) hza rfl rfl
        (topGet_symm C hca).symm (topGet_symm C hbc).symm,
      pair_eq_of_mem_pair hno h13 h12 h23.symm (nodup4_mk hzb hza hzc hab.symm hbc hca.symm)
        (nodup4_mk hzb hzc hza hbc hab.symm hca) hzb
        (topGet_symm C hab).symm (topGet_symm C hca).symm rfl rfl,
      pair_eq_of_mem_pair hno h13.symm h23.symm h12
        (nodup4_mk hzc hza hzb hca hbc.symm hab)
        (nodup4_mk hzc hzb hza hbc.symm hca hab.symm) hzc rfl rfl
        (topGet_symm C hbc).symm (topGet_symm C hab).symm⟩
  obtain ⟨hxa, hxb, hxc, _⟩ := houtside x hx
  obtain ⟨hya, hyb, hyc, hya_eq, hyb_eq, hyc_eq⟩ := houtside y hy
  have hxy1 := p4_mem0 hno (nodup4_mk hxy hxa hxb hya hyb hab) hxy h12.symm hya_eq rfl
  have hxy2 := p4_mem0 hno (nodup4_mk hxy hxb hxc hyb hyc hbc) hxy h23.symm hyb_eq rfl
  have hxy3 := p4_mem0 hno (nodup4_mk hxy hxc hxa hyc hya hca) hxy h13 hyc_eq rfl
  rcases hxy1 with h | h <;> rcases hxy2 with h' | h' <;> rcases hxy3 with h'' | h'' <;>
    first
    | exact h23 (h.symm.trans h') | exact h12 (h''.symm.trans h)
    | exact h23 (h'.symm.trans h'') | exact h13 (h.symm.trans h') | exact h12 (h.symm.trans h')

private lemma not_hasRainbowCopy_clawGraph_of_not_hasRainbowP4 [Fintype V]
    (hV : 5 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowP4 C) :
    ¬ HasRainbowCopy clawGraph C := by
  rw [hasRainbowCopy_clawGraph_iff]
  rintro ⟨x, u, v, w, hxu, hxv, hxw, huv, huw, hvw, c12, c13, c23⟩
  have htri := not_rainbow_triangle_of_not_hasRainbowP4 hV hno hxu huv hxv.symm
  have huv_eq : C.get u v huv = C.get x u hxu ∨ C.get u v huv = C.get x v hxv := by
    by_contra! hne
    exact htri ⟨Ne.symm hne.1, fun h ↦ c12 (h.trans (topGet_symm C hxv.symm)),
      fun h ↦ hne.2 (h.trans (topGet_symm C hxv.symm))⟩
  rcases huv_eq with h1 | h2
  · refine not_nodup_p4 hno huv hxv.symm hxw
      (nodup4_mk huv hxu.symm huw hxv.symm hvw hxw) ?_
    rw [h1, topGet_symm C hxv.symm]
    exact nodup3_mk c12 c13 c23
  · refine not_nodup_p4 hno huv.symm hxu.symm hxw
      (nodup4_mk huv.symm hxv.symm hvw hxu.symm huw hxw) ?_
    rw [topGet_symm C huv.symm, h2, topGet_symm C hxu.symm]
    exact nodup3_mk c12.symm c23 c13

private lemma exists_isDominantColor_of_not_hasRainbowP4 [Fintype V]
    (hV : 5 ≤ Fintype.card V) {C : SimpleGraph.TopEdgeLabeling V K}
    (hrange : 4 ≤ (Set.range C).ncard) (hno : ¬ HasRainbowP4 C) :
    ∃ d ∈ Set.range C, IsDominantColor C d ∧ IsDominantColorPartition C d := by
  have hclaw := not_hasRainbowCopy_clawGraph_of_not_hasRainbowP4 hV hno
  rcases rainbow_clawGraph_free_structure C hclaw with h1 | ⟨d, hd_mem, hd⟩ | ⟨h3, _⟩
  · exfalso; rcases h1 with h2 | h3 <;> omega
  · exact ⟨d, hd_mem, hd, (isDominantColorPartition_iff_isDominantColor C d).mpr hd⟩
  · exfalso; omega

private lemma exists_fifth_vertex [Fintype V] (hV : Fintype.card V = 5) {a b c d : V}
    (hn : [a, b, c, d].Nodup) :
    ∃ e : V, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ ∀ u : V, u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn
  rcases hn with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, _⟩
  let S : Finset V := {a, b, c, d}
  have hS : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  have hdiff : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hV, hS]
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff
  have he_mem : e ∈ Finset.univ \ S := he_eq ▸ Finset.mem_singleton_self e
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at he_mem
  refine ⟨e, he_mem.1, he_mem.2.1, he_mem.2.2.1, he_mem.2.2.2, fun u ↦ ?_⟩
  by_contra! hu
  have hu_mem : u ∈ Finset.univ \ S := by simp [S, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  rw [he_eq, Finset.mem_singleton] at hu_mem
  exact hu.2.2.2.2 hu_mem

private def all5 (f : Fin 5 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

private lemma all5_eq_true_iff (f : Fin 5 → Bool) :
    all5 f = true ↔ ∀ i : Fin 5, f i = true := by
  constructor
  · intro h i
    simp only [all5, Bool.and_eq_true] at h
    fin_cases i <;> tauto
  · intro h
    simp [all5, h 0, h 1, h 2, h 3, h 4]

private def tbl5 (m40 m41 m42 m43 m02 m13 m03 : Fin 5) (p q : Fin 5) : Fin 5 :=
  match p.1, q.1 with
  | 0, 1 | 1, 0 => 1
  | 1, 2 | 2, 1 => 2
  | 2, 3 | 3, 2 => 3
  | 4, 0 | 0, 4 => m40
  | 4, 1 | 1, 4 => m41
  | 4, 2 | 2, 4 => m42
  | 4, 3 | 3, 4 => m43
  | 0, 2 | 2, 0 => m02
  | 1, 3 | 3, 1 => m13
  | _, _ => m03

private def p5RainbowAt (t : Fin 5 → Fin 5 → Fin 5) (a b c d e : Fin 5) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e &&
    c != d && c != e && d != e &&
  t a b != t b c && t a b != t c d && t a b != t d e &&
    t b c != t c d && t b c != t d e && t c d != t d e

private def witnessP5s : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 2, 1, 4, 3), (2, 3, 0, 1, 4), (3, 0, 1, 2, 4), (0, 3, 4, 1, 2),
   (2, 1, 0, 3, 4), (0, 2, 1, 3, 4), (2, 0, 4, 1, 3), (2, 3, 1, 0, 4),
   (0, 4, 2, 1, 3), (0, 3, 1, 4, 2), (0, 4, 1, 3, 2), (1, 2, 0, 4, 3),
   (0, 1, 3, 2, 4), (1, 2, 4, 0, 3), (2, 0, 1, 3, 4), (0, 2, 3, 1, 4),
   (0, 4, 3, 1, 2), (1, 2, 0, 3, 4), (1, 4, 0, 2, 3), (3, 1, 0, 2, 4),
   (0, 3, 2, 1, 4), (1, 4, 2, 0, 3), (0, 3, 1, 2, 4), (1, 4, 3, 0, 2),
   (0, 1, 4, 3, 2), (1, 0, 2, 3, 4), (3, 2, 0, 1, 4), (1, 0, 3, 2, 4),
   (0, 4, 1, 2, 3), (0, 1, 4, 2, 3), (1, 2, 3, 0, 4)]

private def hasP5Bool (t : Fin 5 → Fin 5 → Fin 5) : Bool :=
  witnessP5s.any fun ⟨a, b, c, d, e⟩ ↦ p5RainbowAt t a b c d e

private lemma exists_p5RainbowAt_of_hasP5Bool {t : Fin 5 → Fin 5 → Fin 5}
    (h : hasP5Bool t = true) : ∃ a b c d e : Fin 5, p5RainbowAt t a b c d e = true := by
  rw [hasP5Bool, List.any_eq_true] at h
  obtain ⟨⟨a, b, c, d, e⟩, _, hok⟩ := h
  exact ⟨a, b, c, d, e, hok⟩

private def matchC (t : Fin 5 → Fin 5 → Fin 5) (apex col : Fin 5) : Bool :=
  all5 fun p : Fin 5 ↦ all5 fun q : Fin 5 ↦
    (p == q || p == apex || q == apex) || t p q == col

private def matchD (t : Fin 5 → Fin 5 → Fin 5) (a b c k1 k2 k3 k4 : Fin 5) : Bool :=
  t b c == k4 &&
  all5 fun p : Fin 5 ↦ all5 fun q : Fin 5 ↦
    p == q ||
    (let v := t p q
     (v == k1 || v == k2 || v == k3 || v == k4) &&
     ((v == k2) == ((p == a && q == b) || (p == b && q == a))) &&
     ((v == k3) == ((p == a && q == c) || (p == c && q == a))) &&
     (!(v == k4) || (p == b && q == c) || (p == c && q == b) || p == a || q == a))

private def matchE (t : Fin 5 → Fin 5 → Fin 5) (a b c d k1 k2 k3 k4 : Fin 5) : Bool :=
  t a b == k2 &&
  all5 fun p : Fin 5 ↦ all5 fun q : Fin 5 ↦
    p == q ||
    (let v := t p q
     (v == k1 || v == k2 || v == k3 || v == k4) &&
     (!(v == k2) || (p == a && q == b) || (p == b && q == a) ||
       (p == c && q == d) || (p == d && q == c)) &&
     ((v == k3) == ((p == a && q == c) || (p == c && q == a) ||
       (p == b && q == d) || (p == d && q == b))) &&
     ((v == k4) == ((p == a && q == d) || (p == d && q == a) ||
       (p == b && q == c) || (p == c && q == b))))

private def matchF (t : Fin 5 → Fin 5 → Fin 5) (a b c d e k1 k2 k3 k4 : Fin 5) : Bool :=
  all5 fun p : Fin 5 ↦ all5 fun q : Fin 5 ↦
    p == q ||
    (let v := t p q
     ((v == k1) == ((p == a && q == d) || (p == d && q == a) ||
       (p == a && q == e) || (p == e && q == a) ||
       (p == b && q == c) || (p == c && q == b))) &&
     ((v == k2) == ((p == b && q == d) || (p == d && q == b) ||
       (p == b && q == e) || (p == e && q == b) ||
       (p == a && q == c) || (p == c && q == a))) &&
     ((v == k3) == ((p == c && q == d) || (p == d && q == c) ||
       (p == c && q == e) || (p == e && q == c) ||
       (p == a && q == b) || (p == b && q == a))) &&
     ((v == k4) == ((p == d && q == e) || (p == e && q == d))))

private def okTemplate (t : Fin 5 → Fin 5 → Fin 5) : Bool :=
  hasP5Bool t ||
  matchC t 1 3 || matchC t 2 1 ||
  matchD t 0 1 2 3 1 0 2 || matchD t 1 0 2 3 1 2 0 || matchD t 1 0 4 3 1 0 2 ||
  matchD t 1 2 4 3 2 0 1 || matchD t 2 0 1 3 0 2 1 || matchD t 2 0 3 1 0 3 2 ||
  matchD t 2 1 3 1 2 3 0 ||
  matchE t 0 1 2 3 3 1 0 2 || matchE t 0 1 2 4 3 1 0 2 || matchE t 0 2 1 4 3 0 1 2 ||
  matchE t 1 2 0 4 3 2 1 0 || matchE t 1 4 0 2 3 0 1 2 || matchE t 2 3 0 1 1 3 0 2 ||
  matchF t 0 1 4 2 3 0 2 1 3 || matchF t 0 3 4 1 2 1 3 0 2 || matchF t 1 2 4 0 3 1 3 2 0

private lemma okTemplate_case1_0 (m43 : Fin 3) (m42 m02 m13 m03 : Fin 5) :
    okTemplate (tbl5 (0 : Fin 3).succ.castSucc 0 m42 m43.succ.castSucc m02 m13 m03) = true := by
  fin_cases m43 <;> [ (revert m42 m02 m13 m03; decide);
    (revert m42 m02 m13 m03; decide); (revert m42 m02 m13 m03; decide) ]

private lemma okTemplate_case1_1 (m43 : Fin 3) (m42 m02 m13 m03 : Fin 5) :
    okTemplate (tbl5 (1 : Fin 3).succ.castSucc 0 m42 m43.succ.castSucc m02 m13 m03) = true := by
  fin_cases m43 <;> [ (revert m42 m02 m13 m03; decide);
    (revert m42 m02 m13 m03; decide); (revert m42 m02 m13 m03; decide) ]

private lemma okTemplate_case1_2 (m43 : Fin 3) (m42 m02 m13 m03 : Fin 5) :
    okTemplate (tbl5 (2 : Fin 3).succ.castSucc 0 m42 m43.succ.castSucc m02 m13 m03) = true := by
  fin_cases m43 <;> [ (revert m42 m02 m13 m03; decide);
    (revert m42 m02 m13 m03; decide); (revert m42 m02 m13 m03; decide) ]

private lemma okTemplate_case2_0 (m43 : Fin 3) (m41 m42 : Fin 4) (m13 m03 : Fin 5) :
    okTemplate (tbl5 (0 : Fin 3).succ.castSucc m41.succ m42.succ m43.succ.castSucc
      0 m13 m03) = true := by
  fin_cases m43 <;> fin_cases m41 <;> fin_cases m42 <;> revert m13 m03 <;> decide

private lemma okTemplate_case2_1 (m43 : Fin 3) (m41 m42 : Fin 4) (m13 m03 : Fin 5) :
    okTemplate (tbl5 (1 : Fin 3).succ.castSucc m41.succ m42.succ m43.succ.castSucc
      0 m13 m03) = true := by
  fin_cases m43 <;> fin_cases m41 <;> fin_cases m42 <;> revert m13 m03 <;> decide

private lemma okTemplate_case2_2 (m43 : Fin 3) (m41 m42 : Fin 4) (m13 m03 : Fin 5) :
    okTemplate (tbl5 (2 : Fin 3).succ.castSucc m41.succ m42.succ m43.succ.castSucc
      0 m13 m03) = true := by
  fin_cases m43 <;> fin_cases m41 <;> fin_cases m42 <;> revert m13 m03 <;> decide

private lemma okTemplate_case3 (m40 m43 : Fin 3) (m41 m42 m02 m13 : Fin 4) :
    okTemplate (tbl5 m40.succ.castSucc m41.succ m42.succ m43.succ.castSucc
      m02.succ m13.succ 0) = true := by
  fin_cases m40 <;> fin_cases m43 <;> fin_cases m41 <;> fin_cases m42 <;>
    revert m02 m13 <;> decide

private lemma p5RainbowAt_false {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) (f : K → Fin 5) (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq))) :
    hasP5Bool t = false := by
  by_contra htrue
  have h1 := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨a, b, c, d, e, hp⟩ := exists_p5RainbowAt_of_hasP5Bool h1
  simp only [p5RainbowAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hae⟩, hbc⟩, hbd⟩, hbe⟩, hcd⟩, hce⟩, hde⟩,
    c12⟩, c13⟩, c14⟩, c23⟩, c24⟩, c34⟩
  have e1 := ht a b hab; have e2 := ht b c hbc
  have e3 := ht c d hcd; have e4 := ht d e hde
  refine hno ((hasRainbowCopy_pathGraph_five_iff C).mpr
    ⟨v a, v b, v c, v d, v e, hv.ne hab, hv.ne hbc, hv.ne hcd, hv.ne hde, ?_, ?_⟩)
  · exact (List.nodup_map_iff hv).mpr
      (nodup5_mk hab hac had hae hbc hbd hbe hcd hce hde)
  · exact nodup4_mk
      (fun h ↦ c12 (e1.trans ((congrArg f h).trans e2.symm)))
      (fun h ↦ c13 (e1.trans ((congrArg f h).trans e3.symm)))
      (fun h ↦ c14 (e1.trans ((congrArg f h).trans e4.symm)))
      (fun h ↦ c23 (e2.trans ((congrArg f h).trans e3.symm)))
      (fun h ↦ c24 (e2.trans ((congrArg f h).trans e4.symm)))
      (fun h ↦ c34 (e3.trans ((congrArg f h).trans e4.symm)))

private lemma matchC_sound {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u)
    {C : SimpleGraph.TopEdgeLabeling V K} {k : Fin 4 → K}
    (f : K → Fin 5) (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc → c = k i)
    (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)))
    (apex : Fin 5) (col : Fin 4) (hm : matchC t apex col.castSucc = true) :
    IsNearlyMonochromatic C := by
  rw [isNearlyMonochromatic_iff]
  refine ⟨v apex, k col, fun {x y} hxy hx hy ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hcov x; obtain ⟨q, rfl⟩ := hcov y
  have hpq : p ≠ q := fun h ↦ hxy (congrArg v h)
  simp only [matchC, all5_eq_true_iff, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm p q with ((h1 | h2) | h3) | h4
  · exact absurd h1 hpq
  · exact absurd (congrArg v h2) hx
  · exact absurd (congrArg v h3) hy
  · exact hf _ col ((ht p q hpq).symm.trans h4)

private lemma pair1_iff {v : Fin 5 → V} (hv : Function.Injective v) (p q a b : Fin 5) :
    ((p == a && q == b) || (p == b && q == a)) = true ↔ s(v p, v q) = s(v a, v b) := by
  simp [hv.eq_iff]

private lemma pair2_iff {v : Fin 5 → V} (hv : Function.Injective v) (p q a b c d : Fin 5) :
    (p == a && q == b || p == b && q == a || (p == c && q == d || p == d && q == c)) = true ↔
      s(v p, v q) = s(v a, v b) ∨ s(v p, v q) = s(v c, v d) := by
  simp [hv.eq_iff]

private lemma pair3_iff {v : Fin 5 → V} (hv : Function.Injective v) (p q a b c d e f : Fin 5) :
    (p == a && q == b || p == b && q == a || (p == c && q == d || p == d && q == c) ||
      (p == e && q == f || p == f && q == e)) = true ↔
      s(v p, v q) = s(v a, v b) ∨ s(v p, v q) = s(v c, v d) ∨ s(v p, v q) = s(v e, v f) := by
  simp [hv.eq_iff, or_assoc]

private lemma bool_beq_eq_iff (b₁ b₂ : Bool) :
    (b₁ == b₂) = true ↔ (b₁ = true ↔ b₂ = true) := by
  cases b₁ <;> cases b₂ <;> simp

private lemma finCell {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u) (C : SimpleGraph.TopEdgeLabeling V K)
    {x y : V} (hxy : x ≠ y) :
    ∃ p q : Fin 5, ∃ hpq : p ≠ q,
      v p = x ∧ v q = y ∧ C.get x y hxy = C.get (v p) (v q) (hv.ne hpq) := by
  obtain ⟨p, rfl⟩ := hcov x; obtain ⟨q, rfl⟩ := hcov y
  exact ⟨p, q, fun h ↦ hxy (congrArg v h), rfl, rfl, rfl⟩

private lemma matchD_sound {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u) {C : SimpleGraph.TopEdgeLabeling V K}
    {k : Fin 4 → K} (hk : Function.Injective k)
    (f : K → Fin 5) (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)))
    (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i₁ i₂ i₃ i₄ : Fin 4) (hi : [i₁, i₂, i₃, i₄].Nodup)
    (hm : matchD t a b c i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc = true) :
    IsP5TypeD C := by
  rw [matchD, Bool.and_eq_true, beq_iff_eq, all5_eq_true_iff] at hm
  have hconj : ∀ p q : Fin 5, p ≠ q →
      (t p q = i₁.castSucc ∨ t p q = i₂.castSucc ∨ t p q = i₃.castSucc ∨ t p q = i₄.castSucc) ∧
      ((t p q == i₂.castSucc) == (p == a && q == b || p == b && q == a)) = true ∧
      ((t p q == i₃.castSucc) == (p == a && q == c || p == c && q == a)) = true ∧
      (!(t p q == i₄.castSucc) || (p == b && q == c || p == c && q == b) ||
        p == a || q == a) = true := fun p q hpq ↦ by
    have hp := ((all5_eq_true_iff _).mp (hm.2 p) q)
    rw [Bool.or_eq_true] at hp
    have hp' := hp.resolve_left (fun h ↦ hpq (beq_iff_eq.mp h))
    simp only [Bool.and_eq_true] at hp'
    have hmem := hp'.1.1.1; simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    exact ⟨by rcases hmem with ((h | h) | h) | h <;> tauto, hp'.1.1.2, hp'.1.2,
      by simpa [Bool.or_assoc] using hp'.2⟩
  rw [isP5TypeD_iff]
  refine ⟨v a, v b, v c, k i₁, k i₂, k i₃, k i₄,
    nodup3_mk (hv.ne hab) (hv.ne hac) (hv.ne hbc), (List.nodup_map_iff hk).mpr hi, ?_, ?_,
    fun _ ↦ (hf _ i₄).mp ((ht b c hbc).symm.trans hm.1), ?_, ?_⟩
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h := (hconj p q hpq).2.1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₂, pair1_iff hv] at h
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h := (hconj p q hpq).2.2.1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₃, pair1_iff hv] at h
  · intro x y hxy hc; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq] at hc
    have h4 := (hconj p q hpq).2.2.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_true,
      beq_iff_eq] at h4
    rw [ht p q hpq, (hf _ i₄).mpr hc] at h4; simp only [or_assoc] at h4
    rcases h4 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
    · exact False.elim (h rfl)
    · exact Or.inl rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have hmem := (hconj p q hpq).1
    rw [ht p q hpq, hf _ i₁, hf _ i₂, hf _ i₃, hf _ i₄] at hmem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

private lemma matchE_sound {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u) {C : SimpleGraph.TopEdgeLabeling V K}
    {k : Fin 4 → K} (hk : Function.Injective k)
    (f : K → Fin 5) (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)))
    (a b c d : Fin 5) (hn : [a, b, c, d].Nodup)
    (i₁ i₂ i₃ i₄ : Fin 4) (hi : [i₁, i₂, i₃, i₄].Nodup)
    (hm : matchE t a b c d i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc = true) :
    IsP5TypeE C := by
  rw [matchE, Bool.and_eq_true, beq_iff_eq, all5_eq_true_iff] at hm
  have hab : a ≠ b := by simp only [List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.1
  have hconj : ∀ p q : Fin 5, p ≠ q →
      (t p q = i₁.castSucc ∨ t p q = i₂.castSucc ∨ t p q = i₃.castSucc ∨ t p q = i₄.castSucc) ∧
      (!(t p q == i₂.castSucc) || (p == a && q == b || p == b && q == a ||
        (p == c && q == d || p == d && q == c))) = true ∧
      ((t p q == i₃.castSucc) ==
        (p == a && q == c || p == c && q == a || (p == b && q == d || p == d && q == b))) =
        true ∧
      ((t p q == i₄.castSucc) ==
        (p == a && q == d || p == d && q == a || (p == b && q == c || p == c && q == b))) =
        true := fun p q hpq ↦ by
    have hp := (all5_eq_true_iff _).mp (hm.2 p) q
    rw [Bool.or_eq_true] at hp
    have hp' := hp.resolve_left (fun h ↦ hpq (beq_iff_eq.mp h))
    simp only [Bool.and_eq_true] at hp'
    have hmem := hp'.1.1.1; simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    exact ⟨by rcases hmem with ((h | h) | h) | h <;> tauto,
      by simpa [Bool.or_assoc] using hp'.1.1.2,
      by simpa [Bool.or_assoc] using hp'.1.2,
      by simpa [Bool.or_assoc] using hp'.2⟩
  rw [isP5TypeE_iff]
  refine ⟨v a, v b, v c, v d, k i₁, k i₂, k i₃, k i₄,
    (List.nodup_map_iff hv).mpr hn, (List.nodup_map_iff hk).mpr hi,
    fun _ ↦ (hf _ i₂).mp ((ht a b hab).symm.trans hm.1), ?_, ?_, ?_, ?_⟩
  · intro x y hxy hc; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq] at hc
    have h2 := (hconj p q hpq).2.1
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_true,
      beq_iff_eq] at h2
    rw [ht p q hpq, (hf _ i₂).mpr hc] at h2; simp only [or_assoc] at h2
    rcases h2 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (h rfl)
    · exact Or.inl rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr rfl
    · exact Or.inr Sym2.eq_swap
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h3 := (hconj p q hpq).2.2.1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₃, pair2_iff hv] at h3
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h4 := (hconj p q hpq).2.2.2
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₄, pair2_iff hv] at h4
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have hmem := (hconj p q hpq).1
    rw [ht p q hpq, hf _ i₁, hf _ i₂, hf _ i₃, hf _ i₄] at hmem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

private lemma matchF_sound {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u) {C : SimpleGraph.TopEdgeLabeling V K}
    {k : Fin 4 → K} (hk : Function.Injective k)
    (f : K → Fin 5) (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)))
    (a b c d e : Fin 5) (hn : [a, b, c, d, e].Nodup)
    (i₁ i₂ i₃ i₄ : Fin 4) (hi : [i₁, i₂, i₃, i₄].Nodup)
    (hm : matchF t a b c d e i₁.castSucc i₂.castSucc i₃.castSucc i₄.castSucc = true) :
    IsP5TypeF C := by
  rw [matchF, all5_eq_true_iff] at hm
  have hc : ∀ u : V, u = v a ∨ u = v b ∨ u = v c ∨ u = v d ∨ u = v e := fun u ↦ by
    obtain ⟨p, rfl⟩ := hcov u
    have hu : ([a, b, c, d, e] : List (Fin 5)).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hn]; rfl)
    have hmem : p ∈ [a, b, c, d, e] := by rw [← List.mem_toFinset, hu]; exact Finset.mem_univ p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hconj : ∀ p q : Fin 5, p ≠ q →
      ((t p q == i₁.castSucc) == (p == a && q == d || p == d && q == a ||
        (p == a && q == e || p == e && q == a) || (p == b && q == c || p == c && q == b))) =
        true ∧
      ((t p q == i₂.castSucc) == (p == b && q == d || p == d && q == b ||
        (p == b && q == e || p == e && q == b) || (p == a && q == c || p == c && q == a))) =
        true ∧
      ((t p q == i₃.castSucc) == (p == c && q == d || p == d && q == c ||
        (p == c && q == e || p == e && q == c) || (p == a && q == b || p == b && q == a))) =
        true ∧
      ((t p q == i₄.castSucc) == (p == d && q == e || p == e && q == d)) = true := fun p q hpq ↦ by
    have hp := (all5_eq_true_iff _).mp (hm p) q
    rw [Bool.or_eq_true] at hp
    have hp' := hp.resolve_left (fun h ↦ hpq (beq_iff_eq.mp h))
    simp only [Bool.and_eq_true] at hp'
    exact ⟨by simpa [Bool.or_assoc] using hp'.1.1.1, by simpa [Bool.or_assoc] using hp'.1.1.2,
      by simpa [Bool.or_assoc] using hp'.1.2, hp'.2⟩
  rw [isP5TypeF_iff]
  refine ⟨v a, v b, v c, v d, v e, k i₁, k i₂, k i₃, k i₄,
    (List.nodup_map_iff hv).mpr hn, (List.nodup_map_iff hk).mpr hi, hc, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h1 := (hconj p q hpq).1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₁, pair3_iff hv] at h1
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h2 := (hconj p q hpq).2.1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₂, pair3_iff hv] at h2
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h3 := (hconj p q hpq).2.2.1
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₃, pair3_iff hv] at h3
  · intro x y hxy; obtain ⟨p, q, hpq, rfl, rfl, heq⟩ := finCell hv hcov C hxy; rw [heq]
    have h4 := (hconj p q hpq).2.2.2
    rwa [bool_beq_eq_iff, beq_iff_eq, ht p q hpq, hf _ i₄, pair1_iff hv] at h4

private lemma lift_okTemplate {v : Fin 5 → V} (hv : Function.Injective v)
    (hcov : ∀ u : V, ∃ i : Fin 5, v i = u) {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C)
    {k : Fin 4 → K} (hk : Function.Injective k) (f : K → Fin 5)
    (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (t : Fin 5 → Fin 5 → Fin 5)
    (ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)))
    (hok : okTemplate t = true) :
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ IsP5TypeF C := by
  have hp5 := p5RainbowAt_false hno hv f t ht
  simp only [okTemplate, hp5, Bool.false_or, Bool.or_eq_true] at hok
  have hf' : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc → c = k i := fun c i ↦ (hf c i).mp
  rcases hok with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl (matchC_sound hv hcov f hf' t ht 1 3 h)
  · exact Or.inl (matchC_sound hv hcov f hf' t ht 2 1 h)
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 0 1 2 (by decide) (by decide)
      (by decide) 3 1 0 2 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 1 0 2 (by decide) (by decide)
      (by decide) 3 1 2 0 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 1 0 4 (by decide) (by decide)
      (by decide) 3 1 0 2 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 1 2 4 (by decide) (by decide)
      (by decide) 3 2 0 1 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 2 0 1 (by decide) (by decide)
      (by decide) 3 0 2 1 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 2 0 3 (by decide) (by decide)
      (by decide) 1 0 3 2 (by decide) h))
  · exact Or.inr (Or.inl (matchD_sound hv hcov hk f hf t ht 2 1 3 (by decide) (by decide)
      (by decide) 1 2 3 0 (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 0 1 2 3 (by decide)
      3 1 0 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 0 1 2 4 (by decide)
      3 1 0 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 0 2 1 4 (by decide)
      3 0 1 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 1 2 0 4 (by decide)
      3 2 1 0 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 1 4 0 2 (by decide)
      3 0 1 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (matchE_sound hv hcov hk f hf t ht 2 3 0 1 (by decide)
      1 3 0 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (matchF_sound hv hcov hk f hf t ht 0 1 4 2 3 (by decide)
      0 2 1 3 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (matchF_sound hv hcov hk f hf t ht 0 3 4 1 2 (by decide)
      1 3 0 2 (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (matchF_sound hv hcov hk f hf t ht 1 2 4 0 3 (by decide)
      1 3 2 0 (by decide) h)))

private lemma ex_succ_castSucc {k : Fin 4 → K} {x : K} {y : Fin 5} (f : K → Fin 5)
    (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (hx : x = k 1 ∨ x = k 2 ∨ x = k 3) (hy : y = f x) :
    ∃ z : Fin 3, y = z.succ.castSucc := by
  subst hy
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, (hf _ 1).mpr rfl⟩
  · exact ⟨1, (hf _ 2).mpr rfl⟩
  · exact ⟨2, (hf _ 3).mpr rfl⟩

private lemma ex_succ_ne_zero {k : Fin 4 → K} {x : K} {y : Fin 5} (f : K → Fin 5)
    (hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i)
    (hx : x ≠ k 0) (hy : y = f x) : ∃ z : Fin 4, y = z.succ := by
  have hne : y ≠ 0 := fun h ↦ hx ((hf x 0).mp (hy.symm.trans h))
  exact ⟨y.pred hne, (Fin.succ_pred y hne).symm⟩

private lemma case_p4_five_norm {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) {v : Fin 5 → V}
    (hv : Function.Injective v) (hcov : ∀ u : V, ∃ i : Fin 5, v i = u)
    {k : Fin 4 → K} (hk : Function.Injective k)
    (he01 : C.get (v 0) (v 1) (hv.ne (by decide)) = k 1)
    (he12 : C.get (v 1) (v 2) (hv.ne (by decide)) = k 2)
    (he23 : C.get (v 2) (v 3) (hv.ne (by decide)) = k 3)
    (hnorm : C.get (v 4) (v 1) (hv.ne (by decide)) = k 0 ∨
      (C.get (v 4) (v 1) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 4) (v 2) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 0) (v 2) (hv.ne (by decide)) = k 0) ∨
      (C.get (v 4) (v 1) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 4) (v 2) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 0) (v 2) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 1) (v 3) (hv.ne (by decide)) ≠ k 0 ∧
       C.get (v 0) (v 3) (hv.ne (by decide)) = k 0)) :
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ IsP5TypeF C := by
  classical
  let f : K → Fin 5 := fun c ↦
    if c = k 0 then 0 else if c = k 1 then 1 else if c = k 2 then 2 else if c = k 3 then 3 else 4
  have hf : ∀ c : K, ∀ i : Fin 4, f c = i.castSucc ↔ c = k i := fun c i ↦ by
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · fin_cases i <;> simp only [f] at hc <;> split_ifs at hc <;> first | assumption | contradiction
    · subst hc; fin_cases i <;> simp [f, hk.ne]
  let m40 := f (C.get (v 4) (v 0) (hv.ne (by decide)))
  let m41 := f (C.get (v 4) (v 1) (hv.ne (by decide)))
  let m42 := f (C.get (v 4) (v 2) (hv.ne (by decide)))
  let m43 := f (C.get (v 4) (v 3) (hv.ne (by decide)))
  let m02 := f (C.get (v 0) (v 2) (hv.ne (by decide)))
  let m13 := f (C.get (v 1) (v 3) (hv.ne (by decide)))
  let m03 := f (C.get (v 0) (v 3) (hv.ne (by decide)))
  let t := tbl5 m40 m41 m42 m43 m02 m13 m03
  have ht : ∀ p q : Fin 5, (hpq : p ≠ q) → t p q = f (C.get (v p) (v q) (hv.ne hpq)) := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> dsimp only [t, tbl5, m40, m41, m42, m43, m02, m13, m03] <;>
      first
      | exact absurd rfl hpq
      | exact ((hf _ 1).mpr he01).symm
      | exact ((hf _ 1).mpr ((topGet_symm C _).trans he01)).symm
      | exact ((hf _ 2).mpr he12).symm
      | exact ((hf _ 2).mpr ((topGet_symm C _).trans he12)).symm
      | exact ((hf _ 3).mpr he23).symm
      | exact ((hf _ 3).mpr ((topGet_symm C _).trans he23)).symm
      | exact congrArg f (congrArg C (Subtype.ext rfl))
      | exact congrArg f (congrArg C (Subtype.ext Sym2.eq_swap))
  refine lift_okTemplate hv hcov hno hk f hf t ht ?_
  have h12 : k 1 ≠ k 2 := hk.ne (by decide); have h13 : k 1 ≠ k 3 := hk.ne (by decide)
  have h23 : k 2 ≠ k 3 := hk.ne (by decide)
  have hm40_123 := p5_fin_edge0 hno hv 4 0 1 2 3 (by decide) h12 h13 h23 he01 he12 he23
  have hm43_123 : C.get (v 4) (v 3) (hv.ne (by decide)) = k 1 ∨
      C.get (v 4) (v 3) (hv.ne (by decide)) = k 2 ∨
      C.get (v 4) (v 3) (hv.ne (by decide)) = k 3 := by
    rw [topGet_symm C (hv.ne (by decide))]
    exact p5_fin_edge3 hno hv 0 1 2 3 4 (by decide) h12 h13 h23 he01 he12 he23
  obtain ⟨x40, hx40⟩ := ex_succ_castSucc f hf hm40_123 (rfl : m40 = _)
  obtain ⟨x43, hx43⟩ := ex_succ_castSucc f hf hm43_123 (rfl : m43 = _)
  dsimp only [t]
  rcases hnorm with h41 | ⟨h41, h42, h02'⟩ | ⟨h41, h42, h02', h13', h03'⟩
  · have hx41 : m41 = 0 := (hf _ 0).mpr h41
    rw [hx40, hx41, hx43]
    fin_cases x40
    · exact okTemplate_case1_0 x43 m42 m02 m13 m03
    · exact okTemplate_case1_1 x43 m42 m02 m13 m03
    · exact okTemplate_case1_2 x43 m42 m02 m13 m03
  · obtain ⟨x41, hx41⟩ := ex_succ_ne_zero f hf h41 (rfl : m41 = _)
    obtain ⟨x42, hx42⟩ := ex_succ_ne_zero f hf h42 (rfl : m42 = _)
    have hx02 : m02 = 0 := (hf _ 0).mpr h02'
    rw [hx40, hx41, hx42, hx43, hx02]
    fin_cases x40
    · exact okTemplate_case2_0 x43 x41 x42 m13 m03
    · exact okTemplate_case2_1 x43 x41 x42 m13 m03
    · exact okTemplate_case2_2 x43 x41 x42 m13 m03
  · obtain ⟨x41, hx41⟩ := ex_succ_ne_zero f hf h41 (rfl : m41 = _)
    obtain ⟨x42, hx42⟩ := ex_succ_ne_zero f hf h42 (rfl : m42 = _)
    obtain ⟨x02, hx02⟩ := ex_succ_ne_zero f hf h02' (rfl : m02 = _)
    obtain ⟨x13, hx13⟩ := ex_succ_ne_zero f hf h13' (rfl : m13 = _)
    have hx03 : m03 = 0 := (hf _ 0).mpr h03'
    rw [hx40, hx41, hx42, hx43, hx02, hx13, hx03]; exact okTemplate_case3 x40 x43 x41 x42 x02 x13

private lemma case_p4_four_col_card_five [Fintype V] (hV : Fintype.card V = 5)
    {C : SimpleGraph.TopEdgeLabeling V K} (hrange : 4 ≤ (Set.range C).ncard)
    (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) (hp4 : HasRainbowP4 C) :
    IsNearlyMonochromatic C ∨ IsP5TypeD C ∨ IsP5TypeE C ∨ IsP5TypeF C := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hn4, hcol4⟩ := hp4
  obtain ⟨e, hea, heb, hec, hed, hcov5⟩ := exists_fifth_vertex hV hn4
  let c₂ := C.get a b hab; let c₃ := C.get b c hbc; let c₄ := C.get c d hcd
  have hnot_sub : ¬ Set.range C ⊆ ({c₂, c₃, c₄} : Set K) := fun hsub ↦ by
    have hcard : ({c₂, c₃, c₄} : Set K).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    have hle := Set.ncard_le_ncard hsub (by simp); omega
  obtain ⟨c₁, ⟨⟨ed, hed_ne⟩, hc1_eq⟩, hc1_notin⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc1_notin
  rcases hc1_notin with ⟨hc12, hc13, hc14⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hn4 hcol4
  rcases hcol4 with ⟨⟨hc23, hc24⟩, hc34, _⟩
  let v : Fin 5 → V := ![a, b, c, d, e]
  have hv : Function.Injective v := nodup5_to_fin_inj
    (nodup5_mk hab hn4.1.2.1 hn4.1.2.2 hea.symm hbc hn4.2.1.2 heb.symm hcd hec.symm hed.symm)
  have hcov : ∀ u : V, ∃ i : Fin 5, v i = u := fun u ↦ by
    rcases hcov5 u with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  let k : Fin 4 → K := ![c₁, c₂, c₃, c₄]
  have hk := nodup4_to_fin_inj (nodup4_mk hc12 hc13 hc14 hc23 hc24 hc34)
  obtain ⟨p, q, hpq, hcol_pq⟩ :
      ∃ p q : Fin 5, ∃ hpq : p ≠ q, C.get (v p) (v q) (hv.ne hpq) = k 0 := by
    induction ed using Sym2.inductionOn with | hf x y =>
    obtain ⟨p, rfl⟩ := hcov x; obtain ⟨q, rfl⟩ := hcov y
    exact ⟨p, q, fun h ↦ hed_ne (congrArg v h), hc1_eq⟩
  have hc40 : C.get (v 4) (v 0) (hv.ne (by decide)) ≠ k 0 := fun h ↦ by
    have h4 := p5_fin_mem hno hv (i₀ := 4) (i₁ := 0) (i₂ := 1) (i₃ := 2) (i₄ := 3)
      (by decide) (h01 := hv.ne (by decide)) (h12 := hab) (h23 := hbc) (h34 := hcd)
    rw [h] at h4; exact h4 (nodup4_mk hc12 hc13 hc14 hc23 hc24 hc34)
  have hc43 : C.get (v 4) (v 3) (hv.ne (by decide)) ≠ k 0 := fun h ↦ by
    have h4 := p5_fin_mem hno hv (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4)
      (by decide) (h01 := hv.ne (by decide)) (h12 := hv.ne (by decide))
      (h23 := hv.ne (by decide)) (h34 := hv.ne (by decide))
    have h34 : C.get (v 3) (v 4) (hv.ne (by decide)) = k 0 :=
      (topGet_symm C (hv.ne (by decide))).trans h
    change ¬ [C.get a b hab, C.get b c hbc, C.get c d hcd,
      C.get (v 3) (v 4) (hv.ne (by decide))].Nodup at h4
    rw [h34] at h4
    exact h4 (nodup4_mk hc23 hc24 (fun e ↦ hc12 e.symm) hc34
      (fun e ↦ hc13 e.symm) (fun e ↦ hc14 e.symm))
  have hseven : C.get (v 4) (v 1) (hv.ne (by decide)) = k 0 ∨
      C.get (v 4) (v 2) (hv.ne (by decide)) = k 0 ∨
      C.get (v 0) (v 2) (hv.ne (by decide)) = k 0 ∨
      C.get (v 1) (v 3) (hv.ne (by decide)) = k 0 ∨
      C.get (v 0) (v 3) (hv.ne (by decide)) = k 0 := by
    fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq | exact absurd hcol_pq hc40
      | exact absurd ((topGet_symm C _).trans hcol_pq) hc40 | exact absurd hcol_pq hc43
      | exact absurd ((topGet_symm C _).trans hcol_pq) hc43
      | exact absurd (hcol_pq.symm.trans rfl) hc12
      | exact absurd (hcol_pq.symm.trans (topGet_symm C _)) hc12
      | exact absurd (hcol_pq.symm.trans rfl) hc13
      | exact absurd (hcol_pq.symm.trans (topGet_symm C _)) hc13
      | exact absurd (hcol_pq.symm.trans rfl) hc14
      | exact absurd (hcol_pq.symm.trans (topGet_symm C _)) hc14
      | (left; first | exact hcol_pq | exact (topGet_symm C _).trans hcol_pq)
      | (right; left; first | exact hcol_pq | exact (topGet_symm C _).trans hcol_pq)
      | (right; right; left; first | exact hcol_pq | exact (topGet_symm C _).trans hcol_pq)
      | (right; right; right; left; first | exact hcol_pq | exact (topGet_symm C _).trans hcol_pq)
      | (right; right; right; right; first | exact hcol_pq | exact (topGet_symm C _).trans hcol_pq)
  let revIdx : Fin 5 → Fin 5 := ![3, 2, 1, 0, 4]
  let vrev : Fin 5 → V := v ∘ revIdx
  have hvrev : Function.Injective vrev := hv.comp (by decide : Function.Injective revIdx)
  have hcovrev : ∀ u : V, ∃ i : Fin 5, vrev i = u := fun u ↦ by
    rcases hcov5 u with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨3, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩ |
        exact ⟨0, rfl⟩ | exact ⟨4, rfl⟩
  let krev : Fin 4 → K := ![c₁, c₄, c₃, c₂]
  have hkrev := nodup4_to_fin_inj
    (nodup4_mk hc14 hc13 hc12 (fun e ↦ hc34 e.symm) (fun e ↦ hc24 e.symm) (fun e ↦ hc23 e.symm))
  by_cases h41 : C.get (v 4) (v 1) (hv.ne (by decide)) = k 0
  · exact case_p4_five_norm hno hv hcov hk rfl rfl rfl (Or.inl h41)
  · by_cases h42 : C.get (v 4) (v 2) (hv.ne (by decide)) = k 0
    · exact case_p4_five_norm hno hvrev hcovrev hkrev
        (topGet_symm C (hv.ne (by decide))) (topGet_symm C (hv.ne (by decide)))
        (topGet_symm C (hv.ne (by decide))) (Or.inl h42)
    · by_cases h02 : C.get (v 0) (v 2) (hv.ne (by decide)) = k 0
      · exact case_p4_five_norm hno hv hcov hk rfl rfl rfl (Or.inr (Or.inl ⟨h41, h42, h02⟩))
      · by_cases h13 : C.get (v 1) (v 3) (hv.ne (by decide)) = k 0
        · refine case_p4_five_norm hno hvrev hcovrev hkrev
            (topGet_symm C (hv.ne (by decide))) (topGet_symm C (hv.ne (by decide)))
            (topGet_symm C (hv.ne (by decide)))
            (Or.inr (Or.inl ⟨h42, h41, (topGet_symm C (hv.ne (by decide))).trans h13⟩))
        · have h03 : C.get (v 0) (v 3) (hv.ne (by decide)) = k 0 := by
            rcases hseven with h | h | h | h | h <;> first
              | exact absurd h h41 | exact absurd h h42 | exact absurd h h02 |
                exact absurd h h13 | exact h
          exact case_p4_five_norm hno hv hcov hk rfl rfl rfl
            (Or.inr (Or.inr ⟨h41, h42, h02, h13, h03⟩))

/-- Base case `|V| = 5` of Thomason–Wagner's structural theorem: every
rainbow-$P_5$-free edge-coloring of `K_V` on `5` vertices satisfies one of templates `(a)–(f)`. -/
theorem rainbow_pathGraph_five_structure_card_five [Fintype V] (hV : Fintype.card V = 5)
    (C : SimpleGraph.TopEdgeLabeling V K) (hno : ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C) :
    (Set.range C).ncard ≤ 3 ∨
    (∃ d ∈ Set.range C, IsDominantColor C d ∧ IsDominantColorPartition C d) ∨
    IsNearlyMonochromatic C ∨
    IsP5TypeD C ∨
    IsP5TypeE C ∨
    (Fintype.card V = 5 ∧ IsP5TypeF C) := by
  by_cases hle : (Set.range C).ncard ≤ 3
  · exact Or.inl hle
  · have h4 : 4 ≤ (Set.range C).ncard := by omega
    by_cases hp4 : HasRainbowP4 C
    · rcases case_p4_four_col_card_five hV h4 hno hp4 with hC | hD | hE | hF
      · exact Or.inr (Or.inr (Or.inl hC))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hE))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hV, hF⟩))))
    · exact Or.inr (Or.inl (exists_isDominantColor_of_not_hasRainbowP4 (by omega) h4 hp4))

end StructureProof

end Papers.arxiv_2601_13944
