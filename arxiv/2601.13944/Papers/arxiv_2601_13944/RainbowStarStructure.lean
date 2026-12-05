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

import Mathlib.Data.Set.Card

/-!
# Structural Classification of Rainbow $K_{1,3}$-Free Edge-Colorings

Complete formalization of the structural classification of edge-colorings of complete graphs
avoiding a rainbow claw $K_{1,3}$ (`clawGraph`), together with forward rainbow-freeness criteria,
minimum-order consequences for exact $k$-colorings ($k \ge 4$), and a counterexample showing that
surjectivity (`IsExactEdgeLabeling`) is required in the palette-size trichotomy.

## Main declarations

- Forward rainbow-freeness criteria:
  `not_hasRainbowCopy_clawGraph_of_card_le_three`,
  `not_hasRainbowCopy_clawGraph_of_ncard_range_le_two`,
  `not_hasRainbowCopy_clawGraph_of_isDominantColor`,
  `not_hasRainbowCopy_clawGraph_of_isDominantColorPartition`, and
  `not_hasRainbowCopy_clawGraph_of_isG1Coloring`.
- General used-color and exact-$k$ structure theorems:
  `rainbow_clawGraph_free_structure`,
  `isG1Coloring_of_isDominantColor_fin_three`,
  `rainbow_clawGraph_free_exact_structure`,
  `isG1Coloring_of_not_hasRainbowCopy_clawGraph_fin_three`,
  `exists_isDominantColor_of_not_hasRainbowCopy_clawGraph`,
  `two_mul_sub_one_le_of_not_hasRainbowCopy_clawGraph`, and
  `hasRainbowCopy_clawGraph_of_lt_two_mul_sub_one`.
- Non-exact counterexample on $K_4$ with $k = 4$:
  `exists_nonExact_rainbow_clawGraph_free_fin_four`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944v1`):
- Section 1, `\label{th-Star-Structure}` (lines 137–150): `rainbow_clawGraph_free_structure`,
  `rainbow_clawGraph_free_exact_structure`, and `not_hasRainbowCopy_clawGraph_of_isG1Coloring`.

## Formalization Notes

In Section 1 (`\label{th-Star-Structure}`, lines 143–150), a "$k$-edge-coloring" is defined on
line 85 as an arbitrary (not necessarily surjective) map $\gamma : E(K_n) \to [k]$. Without
exactness (`IsExactEdgeLabeling`), a $3$-color rainbow-triangle $G_1(4)$ coloring of $K_4$ viewed
with palette $[4]$ ($k = 4$, leaving color $4$ unused) avoids rainbow $K_{1,3}$ while failing all
three conclusions $(i)$–$(iii)$; see `exists_nonExact_rainbow_clawGraph_free_fin_four` and
`README.md#formalization-notes`. Both the general used-color form `rainbow_clawGraph_free_structure`
and the exact
$k$-coloring form `rainbow_clawGraph_free_exact_structure` are proved here.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Forward Rainbow-$K_{1,3}$-Freeness Criteria -/

section ForwardLemmas

variable {V K : Type*}

private lemma three_le_ncard_of_three_mem {α : Type*} {S : Set α} (hS : S.Finite)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : 3 ≤ S.ncard := by
  have hsub : ({a, b, c} : Set α) ⊆ S := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard : ({a, b, c} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
  exact hcard ▸ Set.ncard_le_ncard hsub hS

/-- Any edge-coloring of a complete graph on at most `3` vertices avoids a rainbow copy of
`clawGraph` ($K_{1,3}$). -/
theorem not_hasRainbowCopy_clawGraph_of_card_le_three [Fintype V]
    {C : SimpleGraph.TopEdgeLabeling V K} (hV : Fintype.card V ≤ 3) :
    ¬ HasRainbowCopy clawGraph C :=
  not_hasRainbowCopy_of_card_lt_card (by rw [Fintype.card_fin]; omega)

/-- Any edge-coloring of a complete graph using at most `2` colors avoids a rainbow copy of
`clawGraph` ($K_{1,3}$). -/
theorem not_hasRainbowCopy_clawGraph_of_ncard_range_le_two
    {C : SimpleGraph.TopEdgeLabeling V K} (hfin : (Set.range C).Finite)
    (hrange : (Set.range C).ncard ≤ 2) : ¬ HasRainbowCopy clawGraph C := by
  rw [hasRainbowCopy_clawGraph_iff]
  rintro ⟨x, u, v, w, hxu, hxv, hxw, _, _, _, h12, h13, h23⟩
  have hmem : ∀ (y : V) (hxy : x ≠ y), C.get x y hxy ∈ Set.range C := fun y hxy ↦
    ⟨⟨s(x, y), hxy⟩, rfl⟩
  have h3 := three_le_ncard_of_three_mem hfin h12 h13 h23 (hmem u hxu) (hmem v hxv) (hmem w hxw)
  omega

/-- If `C` admits a dominant color `d`, then `C` avoids a rainbow copy of `clawGraph`
($K_{1,3}$). -/
theorem not_hasRainbowCopy_clawGraph_of_isDominantColor
    {C : SimpleGraph.TopEdgeLabeling V K} {d : K} (hdom : IsDominantColor C d) :
    ¬ HasRainbowCopy clawGraph C := by
  rw [isDominantColor_iff] at hdom
  rw [hasRainbowCopy_clawGraph_iff]
  rintro ⟨x, u, v, w, hxu, hxv, hxw, _, _, _, h12, h13, h23⟩
  by_cases hu : C.get x u hxu = d
  · have hv : C.get x v hxv ≠ d := fun h ↦ h12 (hu.trans h.symm)
    have hw : C.get x w hxw ≠ d := fun h ↦ h13 (hu.trans h.symm)
    exact h23 (hdom x v w hxv hxw hv hw)
  · by_cases hv : C.get x v hxv = d
    · have hw : C.get x w hxw ≠ d := fun h ↦ h23 (hv.trans h.symm)
      exact h13 (hdom x u w hxu hxw hu hw)
    · exact h12 (hdom x u v hxu hxv hu hv)

/-- If `C` admits a dominant-color partition for `d`, then `C` avoids a rainbow copy of
`clawGraph` ($K_{1,3}$). -/
theorem not_hasRainbowCopy_clawGraph_of_isDominantColorPartition
    {C : SimpleGraph.TopEdgeLabeling V K} {d : K} (hpart : IsDominantColorPartition C d) :
    ¬ HasRainbowCopy clawGraph C :=
  not_hasRainbowCopy_clawGraph_of_isDominantColor
    ((isDominantColorPartition_iff_isDominantColor C d).mp hpart)

private lemma topGet_symm {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {x y : V} (h : x ≠ y) : C.get x y h = C.get y x h.symm :=
  congrArg C (Subtype.ext Sym2.eq_swap)

/-- Every `G_1(n)` coloring (`IsG1Coloring C`) avoids a rainbow copy of `clawGraph` ($K_{1,3}$),
since each vertex in part `P j` is incident only to edges of colors `σ (j - 1)` and `σ j`. -/
theorem not_hasRainbowCopy_clawGraph_of_isG1Coloring
    {C : SimpleGraph.TopEdgeLabeling V K} (hG1 : IsG1Coloring C) :
    ¬ HasRainbowCopy clawGraph C := by
  rw [isG1Coloring_iff] at hG1
  obtain ⟨σ, P, hpart, _, hcross, hwithin⟩ := hG1
  have hinc : ∀ (x y : V) (hxy : x ≠ y) (j : Fin 3),
      x ∈ P j → C.get x y hxy = σ (j - 1) ∨ C.get x y hxy = σ j := by
    intro x y hxy j hx
    obtain ⟨m, hm, _⟩ := hpart y
    have hm_cases : m = j - 1 ∨ m = j ∨ m = j + 1 := by
      fin_cases j <;> fin_cases m <;> decide
    rcases hm_cases with hmj | hmj | hmj
    · rw [hmj] at hm
      left
      have hx' : x ∈ P ((j - 1) + 1) := by simpa [sub_add_cancel] using hx
      exact (topGet_symm C hxy).trans (hcross (j - 1) hxy.symm hm hx')
    · rw [hmj] at hm
      have hx' : x ∈ P ((j - 1) + 1) := by simpa [sub_add_cancel] using hx
      have hy' : y ∈ P ((j - 1) + 1) := by simpa [sub_add_cancel] using hm
      simpa only [sub_add_cancel] using hwithin (j - 1) hxy hx' hy'
    · rw [hmj] at hm
      right
      exact hcross j hxy hx hm
  rw [hasRainbowCopy_clawGraph_iff]
  rintro ⟨x, u, v, w, hxu, hxv, hxw, _, _, _, h12, h13, h23⟩
  obtain ⟨j, hj, _⟩ := hpart x
  rcases hinc x u hxu j hj with hu | hu <;>
    rcases hinc x v hxv j hj with hv | hv <;>
    rcases hinc x w hxw j hj with hw | hw <;>
    first | exact h12 (hu.trans hv.symm) | exact h13 (hu.trans hw.symm) |
      exact h23 (hv.trans hw.symm)

end ForwardLemmas

/-! ### 2. Structural Classification of Rainbow-$K_{1,3}$-Free Colorings -/

section StructureTheorem

private def incidentColors {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K) (v : V) : Set K :=
  {c : K | ∃ (u : V) (h : v ≠ u), C.get v u h = c}

private lemma mem_incidentColors_get {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {v u : V} (h : v ≠ u) : C.get v u h ∈ incidentColors C v :=
  ⟨u, h, rfl⟩

private lemma mem_incidentColors_get_symm {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {u v : V} (h : u ≠ v) : C.get u v h ∈ incidentColors C v :=
  ⟨u, h.symm, topGet_symm C h.symm⟩

private lemma not_three_incidentColors {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy clawGraph C) (v : V) {c₁ c₂ c₃ : K}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : c₁ ∈ incidentColors C v) (h2 : c₂ ∈ incidentColors C v) (h3 : c₃ ∈ incidentColors C v) :
    False := by
  obtain ⟨u₁, hvu₁, rfl⟩ := h1
  obtain ⟨u₂, hvu₂, rfl⟩ := h2
  obtain ⟨u₃, hvu₃, rfl⟩ := h3
  have hu12 : u₁ ≠ u₂ := fun h ↦ by subst h; exact h12 rfl
  have hu13 : u₁ ≠ u₃ := fun h ↦ by subst h; exact h13 rfl
  have hu23 : u₂ ≠ u₃ := fun h ↦ by subst h; exact h23 rfl
  exact hno ((hasRainbowCopy_clawGraph_iff C).mpr
    ⟨v, u₁, u₂, u₃, hvu₁, hvu₂, hvu₃, hu12, hu13, hu23, h12, h13, h23⟩)

private lemma eq_pair_of_two_incidentColors {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy clawGraph C) {v : V} {c₁ c₂ : K} (h12 : c₁ ≠ c₂)
    (h1 : c₁ ∈ incidentColors C v) (h2 : c₂ ∈ incidentColors C v) :
    incidentColors C v = {c₁, c₂} := by
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · by_contra! hne
    exact not_three_incidentColors hno v h12 hne.1.symm hne.2.symm h1 h2 hc
  · rintro (rfl | rfl) <;> assumption

private lemma rainbow_triangle_structure {V K : Type*} {C : SimpleGraph.TopEdgeLabeling V K}
    (hno : ¬ HasRainbowCopy clawGraph C)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h01 : C.get a b hab ≠ C.get b c hbc)
    (h02 : C.get a b hab ≠ C.get c a hca)
    (h12 : C.get b c hbc ≠ C.get c a hca) :
    (Set.range C).ncard = 3 ∧
      ∃ (f : Fin 3 ↪ K) (C' : SimpleGraph.TopEdgeLabeling V (Fin 3)),
        IsG1Coloring C' ∧ C = C'.compRight f := by
  classical
  set c₀ := C.get a b hab
  set c₁ := C.get b c hbc
  set c₂ := C.get c a hca
  have hIa : incidentColors C a = {c₂, c₀} :=
    eq_pair_of_two_incidentColors hno h02.symm
      (mem_incidentColors_get_symm C hca) (mem_incidentColors_get C hab)
  have hIb : incidentColors C b = {c₀, c₁} :=
    eq_pair_of_two_incidentColors hno h01
      (mem_incidentColors_get_symm C hab) (mem_incidentColors_get C hbc)
  have hIc : incidentColors C c = {c₁, c₂} :=
    eq_pair_of_two_incidentColors hno h12
      (mem_incidentColors_get_symm C hbc) (mem_incidentColors_get C hca)
  have hIx : ∀ x : V,
      incidentColors C x = {c₂, c₀} ∨
      incidentColors C x = {c₀, c₁} ∨
      incidentColors C x = {c₁, c₂} := by
    intro x
    by_cases hxa : x = a
    · exact Or.inl (hxa ▸ hIa)
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl (hxb ▸ hIb))
      · by_cases hxc : x = c
        · exact Or.inr (Or.inr (hxc ▸ hIc))
        · have hma : C.get x a hxa ∈ ({c₂, c₀} : Set K) :=
            hIa ▸ mem_incidentColors_get_symm C hxa
          have hmb : C.get x b hxb ∈ ({c₀, c₁} : Set K) :=
            hIb ▸ mem_incidentColors_get_symm C hxb
          have hmc : C.get x c hxc ∈ ({c₁, c₂} : Set K) :=
            hIc ▸ mem_incidentColors_get_symm C hxc
          have hxa_inc : C.get x a hxa ∈ incidentColors C x := mem_incidentColors_get C hxa
          have hxb_inc : C.get x b hxb ∈ incidentColors C x := mem_incidentColors_get C hxb
          have hxc_inc : C.get x c hxc ∈ incidentColors C x := mem_incidentColors_get C hxc
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hma hmb hmc
          rcases hma with ha | ha <;> rcases hmb with hb | hb <;> rcases hmc with hc | hc
          · rw [ha] at hxa_inc; rw [hb] at hxb_inc; rw [hc] at hxc_inc
            exact (not_three_incidentColors hno x h02.symm h12.symm h01
              hxa_inc hxb_inc hxc_inc).elim
          · rw [ha] at hxa_inc; rw [hb] at hxb_inc
            exact Or.inl (eq_pair_of_two_incidentColors hno h02.symm hxa_inc hxb_inc)
          · rw [ha] at hxa_inc; rw [hc] at hxc_inc
            exact Or.inr (Or.inr (eq_pair_of_two_incidentColors hno h12 hxc_inc hxa_inc))
          · rw [ha] at hxa_inc; rw [hb] at hxb_inc
            exact Or.inr (Or.inr (eq_pair_of_two_incidentColors hno h12 hxb_inc hxa_inc))
          · rw [ha] at hxa_inc; rw [hc] at hxc_inc
            exact Or.inr (Or.inl (eq_pair_of_two_incidentColors hno h01 hxa_inc hxc_inc))
          · rw [ha] at hxa_inc; rw [hc] at hxc_inc
            exact Or.inl (eq_pair_of_two_incidentColors hno h02.symm hxc_inc hxa_inc)
          · rw [ha] at hxa_inc; rw [hb] at hxb_inc
            exact Or.inr (Or.inl (eq_pair_of_two_incidentColors hno h01 hxa_inc hxb_inc))
          · rw [ha] at hxa_inc; rw [hb] at hxb_inc; rw [hc] at hxc_inc
            exact (not_three_incidentColors hno x h01 h02 h12
              hxa_inc hxb_inc hxc_inc).elim
  have hrange : Set.range C = {c₀, c₁, c₂} := by
    ext col
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨ed, hed⟩, rfl⟩
      induction ed using Sym2.inductionOn with | hf x y =>
      have hmem : C.get x y hed ∈ incidentColors C x := mem_incidentColors_get C hed
      rcases hIx x with hx | hx | hx
      · rw [hx] at hmem
        rcases hmem with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rw [hx] at hmem
        rcases hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [hx] at hmem
        rcases hmem with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨s(a, b), hab⟩, rfl⟩
      · exact ⟨⟨s(b, c), hbc⟩, rfl⟩
      · exact ⟨⟨s(c, a), hca⟩, rfl⟩
  have hncard : (Set.range C).ncard = 3 := by
    rw [hrange, Set.ncard_insert_of_notMem (by simp [h01, h02]),
      Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]
  let fFun : Fin 3 → K := ![c₀, c₁, c₂]
  have hf_inj : Function.Injective fFun := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [fFun] at hij <;> tauto
  let f : Fin 3 ↪ K := ⟨fFun, hf_inj⟩
  let C' : SimpleGraph.TopEdgeLabeling V (Fin 3) := fun e ↦
    if C e = c₀ then 0 else if C e = c₁ then 1 else 2
  have hcomp : C = C'.compRight f := funext fun e ↦ by
    have he : C e ∈ Set.range C := ⟨e, rfl⟩
    rw [hrange] at he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    change C e = f (if C e = c₀ then 0 else if C e = c₁ then 1 else 2)
    rcases he with h | h | h
    · simp [h, f, fFun]
    · simp [h, h01.symm, f, fFun]
    · simp [h, h02.symm, h12.symm, f, fFun]
  have hget_eq : ∀ {x y : V} (h : x ≠ y) (i : Fin 3),
      C.get x y h = f i ↔ C'.get x y h = i := by
    intro x y h i
    refine ⟨fun hc ↦ hf_inj ?_, fun hc ↦ ?_⟩
    · have h1 : C ⟨s(x, y), h⟩ = f (C' ⟨s(x, y), h⟩) := congrFun hcomp ⟨s(x, y), h⟩
      exact (hc.symm.trans h1).symm
    · have h1 : C ⟨s(x, y), h⟩ = f (C' ⟨s(x, y), h⟩) := congrFun hcomp ⟨s(x, y), h⟩
      exact h1.trans (congrArg f hc)
  let P : Fin 3 → Set V := fun j ↦ {x : V | incidentColors C x = {f (j - 1), f j}}
  have hS01 : ({c₂, c₀} : Set K) ≠ {c₀, c₁} := fun h ↦ by
    have hm : c₂ ∈ ({c₀, c₁} : Set K) := h ▸ Set.mem_insert c₂ {c₀}
    rcases hm with h' | h'
    · exact h02 h'.symm
    · exact h12 h'.symm
  have hS02 : ({c₂, c₀} : Set K) ≠ {c₁, c₂} := fun h ↦ by
    have hm : c₀ ∈ ({c₁, c₂} : Set K) := h ▸ Set.mem_insert_of_mem c₂ (Set.mem_singleton c₀)
    rcases hm with h' | h'
    · exact h01 h'
    · exact h02 h'
  have hS12 : ({c₀, c₁} : Set K) ≠ {c₁, c₂} := fun h ↦ by
    have hm : c₀ ∈ ({c₁, c₂} : Set K) := h ▸ Set.mem_insert c₀ {c₁}
    rcases hm with h' | h'
    · exact h01 h'
    · exact h02 h'
  refine ⟨hncard, f, C', (isG1Coloring_iff).mpr ⟨Equiv.refl (Fin 3), P, ?_, ?_, ?_, ?_⟩, hcomp⟩
  · intro v
    rcases hIx v with hv | hv | hv
    · refine ⟨0, hv, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact (hS01 (hv.symm.trans hj)).elim
      · exact (hS02 (hv.symm.trans hj)).elim
    · refine ⟨1, hv, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hS01 (hj.symm.trans hv)).elim
      · rfl
      · exact (hS12 (hv.symm.trans hj)).elim
    · refine ⟨2, hv, fun j hj ↦ ?_⟩
      fin_cases j
      · exact (hS02 (hj.symm.trans hv)).elim
      · exact (hS12 (hj.symm.trans hv)).elim
      · rfl
  · exact ⟨0, 1, by decide, ⟨a, hIa⟩, ⟨b, hIb⟩⟩
  · intro i x y hxy hx hy
    change C'.get x y hxy = i
    rw [← hget_eq hxy i]
    have hx_eq : incidentColors C x = {f (i - 1), f i} := hx
    have hy_eq : incidentColors C y = {f i, f (i + 1)} := by
      change incidentColors C y = {f ((i + 1) - 1), f (i + 1)} at hy
      rwa [add_sub_cancel_right] at hy
    have hmx : C.get x y hxy ∈ ({f (i - 1), f i} : Set K) := hx_eq ▸ mem_incidentColors_get C hxy
    have hmy : C.get x y hxy ∈ ({f i, f (i + 1)} : Set K) :=
      hy_eq ▸ mem_incidentColors_get_symm C hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmx hmy
    rcases hmx with hx1 | hx2
    · rcases hmy with hy1 | hy2
      · exact hy1
      · exfalso
        have hidx : i - 1 = i + 1 := hf_inj (hx1.symm.trans hy2)
        fin_cases i <;> revert hidx <;> decide
    · exact hx2
  · intro i x y hxy hx _
    change C'.get x y hxy = i ∨ C'.get x y hxy = i + 1
    rw [← hget_eq hxy i, ← hget_eq hxy (i + 1)]
    have hx' : incidentColors C x = {f i, f (i + 1)} := by
      change incidentColors C x = {f ((i + 1) - 1), f (i + 1)} at hx
      rwa [add_sub_cancel_right] at hx
    have hmx : C.get x y hxy ∈ ({f i, f (i + 1)} : Set K) := hx' ▸ mem_incidentColors_get C hxy
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmx

private lemma no_rainbow_triangle_exists_dominant {V K : Type*}
    {C : SimpleGraph.TopEdgeLabeling V K} (hno : ¬ HasRainbowCopy clawGraph C)
    (hnotri : ∀ (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
      ¬ (C.get x y hxy ≠ C.get y z hyz ∧ C.get x y hxy ≠ C.get z x hzx ∧
        C.get y z hyz ≠ C.get z x hzx))
    {γ₁ γ₂ γ₃ : K} (h12 : γ₁ ≠ γ₂) (h13 : γ₁ ≠ γ₃) (h23 : γ₂ ≠ γ₃)
    (hγ₁ : γ₁ ∈ Set.range C) (hγ₂ : γ₂ ∈ Set.range C) (hγ₃ : γ₃ ∈ Set.range C) :
    ∃ d ∈ Set.range C, IsDominantColor C d := by
  have hex_two : ∃ (a b c : V) (hab : a ≠ b) (hac : a ≠ c), C.get a b hab ≠ C.get a c hac := by
    by_contra! hall
    obtain ⟨⟨e₁, he₁⟩, hc₁⟩ := hγ₁
    obtain ⟨⟨e₂, he₂⟩, hc₂⟩ := hγ₂
    induction e₁ using Sym2.inductionOn with | hf x₁ y₁ =>
    induction e₂ using Sym2.inductionOn with | hf x₂ y₂ =>
    by_cases hxx : x₁ = x₂
    · subst hxx
      exact h12 (hc₁.symm.trans ((hall x₁ y₁ y₂ he₁ he₂).trans hc₂))
    · have h1 : C.get x₁ x₂ hxx = γ₁ := (hall x₁ x₂ y₁ hxx he₁).trans hc₁
      have h2 : C.get x₂ x₁ (Ne.symm hxx) = γ₂ := (hall x₂ x₁ y₂ (Ne.symm hxx) he₂).trans hc₂
      exact h12 (h1.symm.trans ((topGet_symm C hxx).trans h2))
  obtain ⟨a, b, c, hab, hac, hcol_bc⟩ := hex_two
  set α₀ := C.get a b hab
  set β₀ := C.get a c hac
  have hIa : incidentColors C a = {α₀, β₀} :=
    eq_pair_of_two_incidentColors hno hcol_bc
      (mem_incidentColors_get C hab) (mem_incidentColors_get C hac)
  have hex_third : ∃ γ ∈ Set.range C, ¬ (γ = α₀ ∨ γ = β₀) := by
    by_contra! hsub
    rcases hsub γ₁ hγ₁ with h1 | h1 <;>
      rcases hsub γ₂ hγ₂ with h2 | h2 <;>
      rcases hsub γ₃ hγ₃ with h3 | h3 <;>
      first | exact h12 (h1.trans h2.symm) | exact h13 (h1.trans h3.symm) |
        exact h23 (h2.trans h3.symm)
  obtain ⟨γ, ⟨⟨ed, huv⟩, hγ_eq⟩, hγ_not⟩ := hex_third
  have hγα : γ ≠ α₀ := fun h ↦ hγ_not (Or.inl h)
  have hγβ : γ ≠ β₀ := fun h ↦ hγ_not (Or.inr h)
  induction ed using Sym2.inductionOn with | hf u v =>
  change C.get u v huv = γ at hγ_eq
  have hau : a ≠ u := fun h ↦ by
    subst h
    have hm : γ ∈ ({α₀, β₀} : Set K) := hIa ▸ (hγ_eq ▸ mem_incidentColors_get C huv)
    simp [hγα, hγβ] at hm
  have hav : a ≠ v := fun h ↦ by
    subst h
    have hm : γ ∈ ({α₀, β₀} : Set K) := hIa ▸ (hγ_eq ▸ mem_incidentColors_get_symm C huv)
    simp [hγα, hγβ] at hm
  have hau_mem : C.get a u hau ∈ ({α₀, β₀} : Set K) := hIa ▸ mem_incidentColors_get C hau
  have hav_mem : C.get a v hav ∈ ({α₀, β₀} : Set K) := hIa ▸ mem_incidentColors_get C hav
  have hau_ne_γ : C.get a u hau ≠ γ := by
    rintro rfl; simp [hγα, hγβ] at hau_mem
  have hav_ne_γ : C.get a v hav ≠ γ := by
    rintro rfl; simp [hγα, hγβ] at hav_mem
  have hd_eq : C.get a u hau = C.get a v hav := by
    by_contra hne
    have hva_eq : C.get v a hav.symm = C.get a v hav := topGet_symm C hav.symm
    refine hnotri a u v hau huv hav.symm ⟨hγ_eq ▸ hau_ne_γ, ?_, ?_⟩
    · rw [hva_eq]; exact hne
    · rw [hγ_eq, hva_eq]; exact hav_ne_γ.symm
  set d := C.get a u hau
  have hd_range : d ∈ Set.range C := ⟨⟨s(a, u), hau⟩, rfl⟩
  have hex_e : ∃ e : K, e ≠ d ∧ e ≠ γ ∧ incidentColors C a = {d, e} := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hau_mem
    rcases hau_mem with hdα | hdβ
    · refine ⟨β₀, fun h ↦ hcol_bc (hdα.symm.trans h.symm), hγβ.symm, ?_⟩
      rw [hIa, hdα]
    · refine ⟨α₀, fun h ↦ hcol_bc (h.trans hdβ), hγα.symm, ?_⟩
      rw [hIa, hdβ, Set.pair_comm]
  obtain ⟨e, hed, heγ, hIa_de⟩ := hex_e
  have hIu : incidentColors C u = {d, γ} :=
    eq_pair_of_two_incidentColors hno hau_ne_γ
      (mem_incidentColors_get_symm C hau) (hγ_eq ▸ mem_incidentColors_get C huv)
  refine ⟨d, hd_range, (isDominantColor_iff C d).mpr fun w x y hwx hwy hx_ne hy_ne ↦ ?_⟩
  by_contra hxy_ne
  have hIw : incidentColors C w = {C.get w x hwx, C.get w y hwy} :=
    eq_pair_of_two_incidentColors hno hxy_ne
      (mem_incidentColors_get C hwx) (mem_incidentColors_get C hwy)
  have hd_not_w : d ∉ incidentColors C w := by
    rw [hIw]; simp [hx_ne.symm, hy_ne.symm]
  have hwa : w ≠ a := fun h ↦ hd_not_w (h ▸ hIa_de ▸ Set.mem_insert d {e})
  have hwu : w ≠ u := fun h ↦ hd_not_w (h ▸ hIu ▸ Set.mem_insert d {γ})
  have hwa_ne_d : C.get w a hwa ≠ d := fun h ↦ hd_not_w (h ▸ mem_incidentColors_get C hwa)
  have hwu_ne_d : C.get w u hwu ≠ d := fun h ↦ hd_not_w (h ▸ mem_incidentColors_get C hwu)
  have hwa_eq_e : C.get w a hwa = e := by
    have hm : C.get w a hwa ∈ ({d, e} : Set K) := hIa_de ▸ mem_incidentColors_get_symm C hwa
    simpa [hwa_ne_d] using hm
  have hwu_eq_γ : C.get w u hwu = γ := by
    have hm : C.get w u hwu ∈ ({d, γ} : Set K) := hIu ▸ mem_incidentColors_get_symm C hwu
    simpa [hwu_ne_d] using hm
  have huw_eq : C.get u w hwu.symm = γ := (topGet_symm C hwu.symm).trans hwu_eq_γ
  refine hnotri w a u hwa hau hwu.symm ⟨hwa_eq_e ▸ hed, ?_, ?_⟩
  · rw [hwa_eq_e, huw_eq]; exact heγ
  · rw [huw_eq]; exact hau_ne_γ

/-- General structural classification of rainbow-$K_{1,3}$-free edge-colorings of a finite
complete graph `K_V` in terms of the used color set `Set.range C`: either at most `2` colors are
used or `|V| ≤ 3`, or some used color `d ∈ Set.range C` is dominant (`IsDominantColor C d`), or
exactly `3` colors are used and `C` is a `G_1(|V|)` coloring on those `3` colors. -/
theorem rainbow_clawGraph_free_structure {V K : Type*} [Fintype V]
    (C : SimpleGraph.TopEdgeLabeling V K) (hno : ¬ HasRainbowCopy clawGraph C) :
    ((Set.range C).ncard ≤ 2 ∨ Fintype.card V ≤ 3) ∨
      (∃ d ∈ Set.range C, IsDominantColor C d) ∨
      ((Set.range C).ncard = 3 ∧
        ∃ (f : Fin 3 ↪ K) (C' : SimpleGraph.TopEdgeLabeling V (Fin 3)),
          IsG1Coloring C' ∧ C = C'.compRight f) := by
  classical
  by_cases htri : ∃ (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a),
      C.get a b hab ≠ C.get b c hbc ∧ C.get a b hab ≠ C.get c a hca ∧
        C.get b c hbc ≠ C.get c a hca
  · obtain ⟨a, b, c, hab, hbc, hca, h01, h02, h12⟩ := htri
    exact Or.inr (Or.inr (rainbow_triangle_structure hno hab hbc hca h01 h02 h12))
  · by_cases hsmall : (Set.range C).ncard ≤ 2 ∨ Fintype.card V ≤ 3
    · exact Or.inl hsmall
    · push Not at hsmall
      have hfin : (Set.range C).Finite := Set.finite_range C
      have hcard3 : 3 ≤ hfin.toFinset.card := by
        have hnc : (Set.range C).ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard3
      obtain ⟨γ₁, γ₂, γ₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
      have hm1 : γ₁ ∈ Set.range C := hfin.mem_toFinset.mp (hTsub (hTeq ▸ by simp))
      have hm2 : γ₂ ∈ Set.range C := hfin.mem_toFinset.mp (hTsub (hTeq ▸ by simp))
      have hm3 : γ₃ ∈ Set.range C := hfin.mem_toFinset.mp (hTsub (hTeq ▸ by simp))
      have hnotri : ∀ (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
          ¬ (C.get x y hxy ≠ C.get y z hyz ∧ C.get x y hxy ≠ C.get z x hzx ∧
            C.get y z hyz ≠ C.get z x hzx) :=
        fun x y z hxy hyz hzx h ↦ htri ⟨x, y, z, hxy, hyz, hzx, h⟩
      exact Or.inr (Or.inl
        (no_rainbow_triangle_exists_dominant hno hnotri h12 h13 h23 hm1 hm2 hm3))

/-- Every exact `3`-edge-coloring of a finite complete graph with a dominant color `d : Fin 3`
satisfies the `G_1` structural template (`IsG1Coloring C`), with one empty part `P 0 = ∅` and two
nonempty parts `P 1 = Q d ∪ Q (d + 1)` and `P 2 = Q (d + 2)`. -/
theorem isG1Coloring_of_isDominantColor_fin_three {V : Type*} [Finite V]
    {C : SimpleGraph.TopEdgeLabeling V (Fin 3)} {d : Fin 3}
    (hC : IsExactEdgeLabeling C) (hdom : IsDominantColor C d) : IsG1Coloring C := by
  have hpart_dom := (isDominantColorPartition_iff_isDominantColor C d).mpr hdom
  rw [isDominantColorPartition_def] at hpart_dom
  obtain ⟨Q, hQpart, hQwithin, hQcross⟩ := hpart_dom
  have hd1 : d + 1 ≠ d := by fin_cases d <;> decide
  have hd2 : d + 2 ≠ d := by fin_cases d <;> decide
  have hd12 : d + 1 ≠ d + 2 := by fin_cases d <;> decide
  have hQ1_ne : (Q (d + 1)).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := two_le_ncard_parts_of_isDominantColorPartition hC hQpart hQwithin hQcross hd1; omega)
  have hQ2_ne : (Q (d + 2)).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    have := two_le_ncard_parts_of_isDominantColorPartition hC hQpart hQwithin hQcross hd2; omega)
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := ![d + 1, d, d + 2]
      invFun := fun x ↦ if x = d + 1 then 0 else if x = d then 1 else 2
      left_inv := fun i ↦ by fin_cases d <;> fin_cases i <;> decide
      right_inv := fun x ↦ by fin_cases d <;> fin_cases x <;> decide }
  let P : Fin 3 → Set V := ![∅, Q d ∪ Q (d + 1), Q (d + 2)]
  rw [isG1Coloring_iff]
  refine ⟨σ, P, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨m, hm, hmu⟩ := hQpart v
    have hm_cases : m = d ∨ m = d + 1 ∨ m = d + 2 := by
      fin_cases d <;> fin_cases m <;> decide
    rcases hm_cases with hmd | hmd | hmd
    · rw [hmd] at hm
      refine ⟨1, Or.inl hm, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim hj
      · rfl
      · exact (hd2 ((hmu (d + 2) hj).trans hmd)).elim
    · rw [hmd] at hm
      refine ⟨1, Or.inr hm, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim hj
      · rfl
      · exact (hd12.symm ((hmu (d + 2) hj).trans hmd)).elim
    · rw [hmd] at hm
      refine ⟨2, hm, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim hj
      · rcases hj with hjd | hjd1
        · exact (hd2.symm ((hmu d hjd).trans hmd)).elim
        · exact (hd12 ((hmu (d + 1) hjd1).trans hmd)).elim
      · rfl
  · obtain ⟨u₁, hu₁⟩ := hQ1_ne
    obtain ⟨u₂, hu₂⟩ := hQ2_ne
    exact ⟨1, 2, by decide, ⟨u₁, Or.inr hu₁⟩, ⟨u₂, hu₂⟩⟩
  · intro i x y hxy hx hy
    fin_cases i
    · exact False.elim hx
    · change C.get x y hxy = d
      rcases hx with hxd | hxd1
      · exact hQcross hxy d (d + 2) hd2.symm hxd hy
      · exact hQcross hxy (d + 1) (d + 2) hd12 hxd1 hy
    · exact False.elim hy
  · intro i x y hxy hx hy
    fin_cases i
    · change C.get x y hxy = d + 1 ∨ C.get x y hxy = d
      rcases hx with hxd | hxd1 <;> rcases hy with hyd | hyd1
      · exact Or.inr ((hQwithin hxy d hxd hyd).elim id id)
      · exact Or.inr (hQcross hxy d (d + 1) hd1.symm hxd hyd1)
      · exact Or.inr (hQcross hxy (d + 1) d hd1 hxd1 hyd)
      · exact (hQwithin hxy (d + 1) hxd1 hyd1).symm
    · change C.get x y hxy = d ∨ C.get x y hxy = d + 2
      exact hQwithin hxy (d + 2) hx hy
    · exact False.elim hx

/-- Exact-$k$ structural classification of rainbow-$K_{1,3}$-free edge-colorings of $K_n$:
for every exact $k$-edge-coloring `C` of `Fin n` avoiding a rainbow `clawGraph` ($K_{1,3}$), either
`(i)` `k ≤ 2` or `n ≤ 3`, `(ii)` `k = 3` and `IsG1Coloring C`, or `(iii)` `4 ≤ k` and some color
`d : Fin k` is dominant (`IsDominantColor C d` and `IsDominantColorPartition C d`). -/
theorem rainbow_clawGraph_free_exact_structure {k n : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C)
    (hno : ¬ HasRainbowCopy clawGraph C) :
    (k ≤ 2 ∨ n ≤ 3) ∨ (k = 3 ∧ IsG1Coloring C) ∨
      (4 ≤ k ∧ ∃ d : Fin k, IsDominantColor C d ∧ IsDominantColorPartition C d) := by
  have hrange_eq : Set.range C = Set.univ :=
    Set.range_eq_univ.mpr (isExactEdgeLabeling_iff.mp hC)
  have hncard : (Set.range C).ncard = k := by
    rw [hrange_eq, Set.ncard_univ, Nat.card_fin]
  rcases rainbow_clawGraph_free_structure C hno with h1 | ⟨d, _, hdom⟩ | ⟨hk3, f, C', hG1, hcomp⟩
  · rw [hncard, Fintype.card_fin] at h1
    exact Or.inl h1
  · by_cases hsmall : k ≤ 2 ∨ n ≤ 3
    · exact Or.inl hsmall
    · push Not at hsmall
      by_cases hk3 : k = 3
      · subst hk3
        exact Or.inr (Or.inl ⟨rfl, isG1Coloring_of_isDominantColor_fin_three hC hdom⟩)
      · exact Or.inr (Or.inr
          ⟨by omega, d, hdom, (isDominantColorPartition_iff_isDominantColor C d).mpr hdom⟩)
  · rw [hncard] at hk3
    subst hk3
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f hbij
    have hcomp' : C = C'.compRight e := hcomp
    rw [hcomp']
    exact Or.inr (Or.inl ⟨rfl, (isG1Coloring_compRight_of_equiv C' e).mpr hG1⟩)

/-- Every exact `3`-edge-coloring of `K_n` (`4 ≤ n`) avoiding a rainbow `clawGraph` ($K_{1,3}$) is
a `G_1(n)` coloring (`IsG1Coloring C`). -/
theorem isG1Coloring_of_not_hasRainbowCopy_clawGraph_fin_three {n : ℕ} (hn : 4 ≤ n)
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3)}
    (hC : IsExactEdgeLabeling C) (hno : ¬ HasRainbowCopy clawGraph C) :
    IsG1Coloring C := by
  rcases rainbow_clawGraph_free_exact_structure C hC hno with h1 | ⟨_, hG1⟩ | ⟨hk4, _⟩
  · omega
  · exact hG1
  · omega

/-- Every exact `k`-edge-coloring of `K_n` with `4 ≤ k` avoiding a rainbow `clawGraph` ($K_{1,3}$)
possesses a dominant color `d : Fin k` (note `4 ≤ n` holds automatically from `4 ≤ k ≤ n.choose 2`).
-/
theorem exists_isDominantColor_of_not_hasRainbowCopy_clawGraph {k n : ℕ} (hk : 4 ≤ k)
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (hC : IsExactEdgeLabeling C) (hno : ¬ HasRainbowCopy clawGraph C) :
    ∃ d : Fin k, IsDominantColor C d ∧ IsDominantColorPartition C d := by
  have hchoose : k ≤ n.choose 2 :=
    (basicLowerBound_le_iff.mp ((exists_isExactEdgeLabeling_fin_iff (by omega)).mp ⟨C, hC⟩)).2
  have hn4 : 4 ≤ n := by
    match n with
    | 0 | 1 | 2 | 3 => simp at hchoose; omega
    | m + 4 => omega
  rcases rainbow_clawGraph_free_exact_structure C hC hno with h1 | ⟨hk3, _⟩ | ⟨_, hex⟩
  · omega
  · omega
  · exact hex

/-- Every exact `k`-edge-coloring of `K_n` with `4 ≤ k` avoiding a rainbow `clawGraph` ($K_{1,3}$)
requires `2 * (k - 1) ≤ n`, since each of the `k - 1` non-dominant color parts has size at least
`2`. -/
theorem two_mul_sub_one_le_of_not_hasRainbowCopy_clawGraph {k n : ℕ} (hk : 4 ≤ k)
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (hC : IsExactEdgeLabeling C) (hno : ¬ HasRainbowCopy clawGraph C) :
    2 * (k - 1) ≤ n := by
  classical
  obtain ⟨d, _, hpart_dom⟩ :=
    exists_isDominantColor_of_not_hasRainbowCopy_clawGraph hk hC hno
  rw [isDominantColorPartition_def] at hpart_dom
  obtain ⟨Q, hQpart, hQwithin, hQcross⟩ := hpart_dom
  let I : Finset (Fin k) := Finset.univ.erase d
  have hfin : ∀ j : Fin k, (Q j).Finite := fun j ↦ Set.toFinite (Q j)
  let S : Fin k → Finset (Fin n) := fun j ↦ (hfin j).toFinset
  have hdisj : (I : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, _, huniq⟩ := hQpart v
    exact hij ((huniq i ((hfin i).mem_toFinset.mp hvi)).trans
      (huniq j ((hfin j).mem_toFinset.mp hvj)).symm)
  have hcard_ge : ∀ j ∈ I, 2 ≤ (S j).card := by
    intro j hj
    have hjd : j ≠ d := (Finset.mem_erase.mp hj).1
    have hnc := two_le_ncard_parts_of_isDominantColorPartition hC hQpart hQwithin hQcross hjd
    rwa [Set.ncard_eq_toFinset_card (Q j) (hfin j)] at hnc
  have hsum : 2 * (k - 1) ≤ ∑ j ∈ I, (S j).card := by
    have h1 : ∑ _j ∈ I, 2 ≤ ∑ j ∈ I, (S j).card := Finset.sum_le_sum hcard_ge
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm] at h1
    exact h1
  have hbi : (I.biUnion S).card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (I.biUnion S))
  rw [Finset.card_biUnion hdisj] at hbi
  omega

/-- When `4 ≤ k` and `n < 2 * (k - 1)`, every exact `k`-edge-coloring of `K_n` necessarily
contains a rainbow copy of `clawGraph` ($K_{1,3}$). -/
theorem hasRainbowCopy_clawGraph_of_lt_two_mul_sub_one {k n : ℕ} (hk : 4 ≤ k)
    (hn : n < 2 * (k - 1)) {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)}
    (hC : IsExactEdgeLabeling C) : HasRainbowCopy clawGraph C := by
  by_contra hno
  exact hn.not_ge (two_mul_sub_one_le_of_not_hasRainbowCopy_clawGraph hk hC hno)

end StructureTheorem

/-! ### 3. Non-Exact Counterexample on $K_4$ ($k = 4$) -/

section Counterexample

private def g1FinFourThree : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 0
      else if x = 0 ∨ y = 0 then 2
      else 1)
    (fun x y _ ↦ by
      fin_cases x <;> fin_cases y <;> rfl)

private def nonExactG1FinFour : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 4) :=
  g1FinFourThree.compRight (Fin.castLEEmb (by decide : 3 ≤ 4))

/-- Counterexample demonstrating that exactness (`IsExactEdgeLabeling`) cannot be omitted in the
palette-size trichotomy for rainbow-$K_{1,3}$-free colorings: on $K_4$ with palette `Fin 4`
($n = 4, k = 4$), a $3$-color rainbow-triangle $G_1(4)$ coloring leaving color `3` unused avoids
rainbow `clawGraph`, satisfies neither `k ≤ 2 ∨ n ≤ 3` nor `k = 3`, and has no dominant color. -/
theorem exists_nonExact_rainbow_clawGraph_free_fin_four :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 4),
      ¬ IsExactEdgeLabeling C ∧
      ¬ HasRainbowCopy clawGraph C ∧
      ¬ ((4 : ℕ) ≤ 2 ∨ (4 : ℕ) ≤ 3) ∧
      (4 : ℕ) ≠ 3 ∧
      (∀ d : Fin 4, ¬ IsDominantColor C d) ∧
      (∀ d : Fin 4, ¬ IsDominantColorPartition C d) := by
  have hG1 : IsG1Coloring g1FinFourThree := by
    rw [isG1Coloring_iff]
    let P : Fin 3 → Set (Fin 4) := ![{0}, {1}, {2, 3}]
    refine ⟨Equiv.refl (Fin 3), P, ?_, ⟨0, 1, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩, ?_, ?_⟩
    · intro v
      fin_cases v
      · refine ⟨0, rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp [P] at hj ⊢
      · refine ⟨1, rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp [P] at hj ⊢
      · refine ⟨2, Or.inl rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp [P] at hj ⊢
      · refine ⟨2, Or.inr rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp [P] at hj ⊢
    · intro i x y hxy hx hy
      rw [g1FinFourThree, SimpleGraph.EdgeLabeling.get_mk]
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [P] at hx hy <;> decide
    · intro i x y hxy hx hy
      rw [g1FinFourThree, SimpleGraph.EdgeLabeling.get_mk]
      fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [P] at hx hy <;>
        first | exact absurd rfl hxy | decide
  have hdom_not : ∀ d : Fin 4, ¬ IsDominantColor nonExactG1FinFour d := by
    intro d hdom
    rw [isDominantColor_iff] at hdom
    fin_cases d
    · exact absurd (hdom 2 0 1 (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hdom 0 1 2 (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hdom 1 0 2 (by decide) (by decide) (by decide) (by decide)) (by decide)
    · exact absurd (hdom 0 1 2 (by decide) (by decide) (by decide) (by decide)) (by decide)
  refine ⟨nonExactG1FinFour, ?_, ?_, by omega, by decide, hdom_not,
    fun d hp ↦ hdom_not d ((isDominantColorPartition_iff_isDominantColor _ d).mp hp)⟩
  · rw [isExactEdgeLabeling_top_iff]
    intro hall
    obtain ⟨x, y, hxy, hc⟩ := hall 3
    revert hxy hc
    fin_cases x <;> fin_cases y <;> decide
  · rw [nonExactG1FinFour,
      hasRainbowCopy_compRight_of_injective g1FinFourThree (Fin.castLEEmb _).injective]
    exact not_hasRainbowCopy_clawGraph_of_isG1Coloring hG1

end Counterexample

end Papers.arxiv_2601_13944
