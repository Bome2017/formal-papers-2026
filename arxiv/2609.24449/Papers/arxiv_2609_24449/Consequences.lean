module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Cuezva, "Marker endomorphisms for
   complex Hénon maps", arXiv:2609.24449, https://arxiv.org/abs/2609.24449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24449.Saturated

/-!
# Consequences of the Saturation Criterion for Single Marker Endomorphisms

This module formalizes Section 4 of Ivan Cuezva,
*Marker endomorphisms for complex Hénon maps* (`arXiv:2609.24449`), deriving combinatorial
consequences of the saturation criterion over any finite two-symbol alphabet `A`
(`Fintype.card A = 2`) together with explicit concrete witnesses and exhaustive small-marker
classifications over `Bool` (`false` for `A`, `true` for `B`).

## Main declarations

* `SymbolicDynamics.FullShift.not_isSaturated_emptyHead`,
  `SymbolicDynamics.FullShift.not_isSaturated_emptyTail`,
  `SymbolicDynamics.FullShift.not_injective_emptyHead_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.not_bijective_emptyHead_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.not_injective_emptyTail_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.not_bijective_emptyTail_singleMarkerEndo`: non-saturation,
  non-injectivity, and non-bijectivity of one-sided single marker endomorphisms `* ω` (`ω ≠ []`)
  and `α *` (`α ≠ []`).
* `SymbolicDynamics.FullShift.exists_head_isSaturated`,
  `SymbolicDynamics.FullShift.exists_head_involutive_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_head_bijective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_head_mem_singleMarkerAutSet`,
  `SymbolicDynamics.FullShift.exists_tail_isSaturated`,
  `SymbolicDynamics.FullShift.exists_tail_involutive_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_tail_bijective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_tail_mem_singleMarkerAutSet`: every nonempty finite word `ω`
  admits a head `α` making `α * ω` saturated (hence a single marker automorphism), and dually
  every nonempty finite word `α` admits a tail `ω` making `α * ω` saturated.
* `SymbolicDynamics.FullShift.exists_head_prefix_not_isSaturated`,
  `SymbolicDynamics.FullShift.exists_head_prefix_not_injective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_head_prefix_not_bijective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_tail_suffix_not_isSaturated`,
  `SymbolicDynamics.FullShift.exists_tail_suffix_not_injective_singleMarkerEndo`,
  `SymbolicDynamics.FullShift.exists_tail_suffix_not_bijective_singleMarkerEndo`: any marker pair
  `α * ω` admits a head prefix extension `γ ++ α` (and dually a tail suffix extension `ω ++ γ`)
  whose single marker endomorphism is not bijective.
* `SymbolicDynamics.FullShift.isSaturated_b_babbaa_bool`,
  `SymbolicDynamics.FullShift.involutive_singleMarkerEndo_b_babbaa_bool`,
  `SymbolicDynamics.FullShift.bijective_singleMarkerEndo_b_babbaa_bool`,
  `SymbolicDynamics.FullShift.bBabbaaAut_mem_singleMarkerAutSet`: verification that `B*BABBAA`
  is saturated and yields a single marker automorphism on `ℤ → Bool`.
* `SymbolicDynamics.FullShift.singleMarkerEndo_conj_empty`,
  `SymbolicDynamics.FullShift.bijective_singleMarkerEndo_flip_iff`,
  `SymbolicDynamics.FullShift.araiMarkers8`,
  `SymbolicDynamics.FullShift.forall_mem_araiMarkers8_isSaturated`,
  `SymbolicDynamics.FullShift.forall_mem_araiMarkers8_bijective`,
  `SymbolicDynamics.FullShift.forall_mem_araiMarkers8_mem_singleMarkerAutSet`: conjugation by
  the unconditional bit-flip marker `*` and verification of Arai's eight single marker
  automorphisms.
* `SymbolicDynamics.FullShift.smallMarkers30List`,
  `SymbolicDynamics.FullShift.smallMarkers30`,
  `SymbolicDynamics.FullShift.smallMarkers30List_nodup`,
  `SymbolicDynamics.FullShift.smallMarkers30_card`,
  `SymbolicDynamics.FullShift.card_insert_empty_smallMarkers30`,
  `SymbolicDynamics.FullShift.headsLe2`, `SymbolicDynamics.FullShift.tailsLe3`,
  `SymbolicDynamics.FullShift.mem_headsLe2_iff`,
  `SymbolicDynamics.FullShift.mem_tailsLe3_iff`,
  `SymbolicDynamics.FullShift.mem_smallMarkers30_iff`,
  `SymbolicDynamics.FullShift.mem_smallMarkers31_iff`: exhaustive classification of all
  bijective single marker endomorphisms on `Bool` with head length `≤ 2` and tail length `≤ 3`.

## Source correspondence

Corresponds to Section 4 of `main.tex`
(`arXiv:2609.24449`):

* One-sided single marker non-bijectivity: `not_isSaturated_emptyHead`,
  `not_isSaturated_emptyTail`, `not_injective_emptyHead_singleMarkerEndo`,
  `not_bijective_emptyHead_singleMarkerEndo`, `not_injective_emptyTail_singleMarkerEndo`,
  `not_bijective_emptyTail_singleMarkerEndo`.
* Automorphism completion (`\label{prop : complete}` and dual remark):
  `exists_head_isSaturated`, `exists_head_bijective_singleMarkerEndo`,
  `exists_head_mem_singleMarkerAutSet`, `exists_tail_isSaturated`,
  `exists_tail_bijective_singleMarkerEndo`, `exists_tail_mem_singleMarkerAutSet`.
* Non-bijective prefix/suffix extension and dual remark:
  `exists_head_prefix_not_isSaturated`, `exists_head_prefix_not_injective_singleMarkerEndo`,
  `exists_head_prefix_not_bijective_singleMarkerEndo`, `exists_tail_suffix_not_isSaturated`,
  `exists_tail_suffix_not_injective_singleMarkerEndo`,
  `exists_tail_suffix_not_bijective_singleMarkerEndo`.
* Concrete non-kneading automorphism `B*BABBAA`: `isSaturated_b_babbaa_bool`,
  `involutive_singleMarkerEndo_b_babbaa_bool`, `bijective_singleMarkerEndo_b_babbaa_bool`,
  `bBabbaaAut_mem_singleMarkerAutSet`.
* Exhaustive small-marker table (`1 ≤ head.length ≤ 2`, `1 ≤ tail.length ≤ 3` and
  `head.length ≤ 2`, `tail.length ≤ 3`): `smallMarkers30List`, `smallMarkers30`,
  `smallMarkers30List_nodup`, `smallMarkers30_card`, `card_insert_empty_smallMarkers30`,
  `headsLe2`, `tailsLe3`, `mem_headsLe2_iff`, `mem_tailsLe3_iff`,
  `mem_smallMarkers30_iff`, `mem_smallMarkers31_iff`.
* Arai's single marker automorphisms and `*`-conjugation: `singleMarkerEndo_conj_empty`,
  `bijective_singleMarkerEndo_flip_iff`, `araiMarkers8`,
  `forall_mem_araiMarkers8_isSaturated`, `forall_mem_araiMarkers8_bijective`,
  `forall_mem_araiMarkers8_mem_singleMarkerAutSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Function

namespace SymbolicDynamics.FullShift

/-! ### 1. One-sided single marker endomorphisms -/

section OneSidedMarkers

/-- An empty-head marker pair `⟨[], ω⟩` with nonempty tail `ω ≠ []` is not saturated (its last
tail letter fails tail saturation). -/
theorem not_isSaturated_emptyHead {A : Type*} {ω : List A} (hω : ω ≠ []) :
    ¬ (⟨[], ω⟩ : MarkerPair A).IsSaturated := by
  intro hsat
  have hlen : 0 < ω.length := List.length_pos_of_ne_nil hω
  let j : Fin ω.length := ⟨ω.length - 1, by omega⟩
  have hj : (⟨[], ω⟩ : MarkerPair A).IsTailSaturatedAt j :=
    (MarkerPair.isSaturated_iff.mp hsat).2 j
  rw [MarkerPair.isTailSaturatedAt_iff] at hj
  rcases hj with hno | hno
  · exact hno (ω[0]'hlen) List.nil_suffix
  · have hdrop : ω.drop (j.1 + 1) = [] := by
      rw [List.drop_eq_nil_iff]
      dsimp only [j]
      omega
    rw [hdrop] at hno
    exact hno List.nil_prefix

/-- An empty-tail marker pair `⟨α, []⟩` with nonempty head `α ≠ []` is not saturated. -/
theorem not_isSaturated_emptyTail {A : Type*} {α : List A} (hα : α ≠ []) :
    ¬ (⟨α, []⟩ : MarkerPair A).IsSaturated := by
  rw [← MarkerPair.isSaturated_rev_iff]
  have hrev : (⟨α, []⟩ : MarkerPair A).rev = ⟨[], α.reverse⟩ := by
    ext <;> simp [MarkerPair.rev_head, MarkerPair.rev_tail]
  rw [hrev]
  exact not_isSaturated_emptyHead (by simpa using hα)

/-- Over a finite two-symbol alphabet, the single marker endomorphism `* ω` with `ω ≠ []` is not
injective. -/
theorem not_injective_emptyHead_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ []) :
    ¬ Injective (singleMarkerEndo hcard ⟨[], ω⟩) :=
  not_injective_singleMarkerEndo_of_not_isSaturated hcard (not_isSaturated_emptyHead hω)

/-- Over a finite two-symbol alphabet, the single marker endomorphism `* ω` with `ω ≠ []` is not
bijective. -/
theorem not_bijective_emptyHead_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ []) :
    ¬ Bijective (singleMarkerEndo hcard ⟨[], ω⟩) :=
  fun h ↦ not_injective_emptyHead_singleMarkerEndo hcard hω h.1

/-- Over a finite two-symbol alphabet, the single marker endomorphism `α *` with `α ≠ []` is not
injective. -/
theorem not_injective_emptyTail_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {α : List A} (hα : α ≠ []) :
    ¬ Injective (singleMarkerEndo hcard ⟨α, []⟩) :=
  not_injective_singleMarkerEndo_of_not_isSaturated hcard (not_isSaturated_emptyTail hα)

/-- Over a finite two-symbol alphabet, the single marker endomorphism `α *` with `α ≠ []` is not
bijective. -/
theorem not_bijective_emptyTail_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {α : List A} (hα : α ≠ []) :
    ¬ Bijective (singleMarkerEndo hcard ⟨α, []⟩) :=
  fun h ↦ not_injective_emptyTail_singleMarkerEndo hcard hα h.1

end OneSidedMarkers

/-! ### 2. Saturated completions of nonempty heads and tails -/

section SaturatedCompletions

private lemma isSaturated_twoSymbol_pair_of_forall_eq {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ [])
    (hconst : ∀ k (hk : k < ω.length), ω[k] = ω[0]'(List.length_pos_of_ne_nil hω)) :
    let a := ω[0]'(List.length_pos_of_ne_nil hω)
    (⟨[a, twoSymbolFlip hcard a], ω⟩ : MarkerPair A).IsSaturated := by
  have hn : 0 < ω.length := List.length_pos_of_ne_nil hω
  set a := ω[0]'hn
  set b := twoSymbolFlip hcard a
  rw [MarkerPair.isSaturated_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [MarkerPair.isHeadSaturatedAt_iff]
    rcases i with ⟨_ | _ | k, hk⟩
    · left
      intro x hpre
      have h0 := hpre.getElem hn
      simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
        List.getElem_cons_zero] at h0
      exact (twoSymbolFlip_ne hcard a).symm h0
    · right
      intro hsuf
      have h0 := hsuf.getElem (by simp : 0 < (([a, b] : List A).take 1).length)
      simp only [List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil,
        List.getElem_cons_zero] at h0
      exact (twoSymbolFlip_ne hcard a).symm h0
    · simp at hk
  · rw [MarkerPair.isTailSaturatedAt_iff]
    dsimp only
    rcases j with ⟨j, hj⟩
    dsimp only at hj
    left
    intro x hsuf
    by_cases hj0 : j = 0
    · have h0 := hsuf.getElem (by simp : 0 < ([a, b] : List A).length)
      simp only [hj0, List.take_zero, List.append_nil, List.length_cons, List.length_nil,
        List.getElem_cons_zero] at h0
      exact (twoSymbolFlip_ne hcard a).symm h0
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have h1 := hsuf.getElem (by simp : 1 < ([a, b] : List A).length)
      have htake_len : (ω.take j).length = j := by simp; omega
      have hidx : ([a, b] ++ [x] ++ ω.take j).length - ([a, b] : List A).length + 1 =
          j + 2 := by
        simp [htake_len]
      have hrhs : ([a, b] ++ [x] ++ ω.take j)[([a, b] ++ [x] ++ ω.take j).length -
          ([a, b] : List A).length + 1]'(by simp [htake_len]) = ω[j - 1]'(by omega) := by
        refine Option.some.inj ?_
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hidx,
          List.getElem?_append_right
            (by simp only [List.cons_append, List.nil_append, List.length_cons,
              List.length_nil]; omega)]
        have hsub : j + 2 - ([a, b] ++ [x]).length = j - 1 := by simp
        rw [hsub, List.getElem?_take_of_lt (by omega)]
      have hlhs : ([a, b] : List A)[1] = b := rfl
      rw [hlhs, hrhs, hconst (j - 1) (by omega)] at h1
      exact twoSymbolFlip_ne hcard a h1

private lemma isSaturated_completed_of_exists_ne {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ [])
    {k₀ : ℕ} (hk₀ : k₀ < ω.length)
    (hne : ω[k₀] ≠ ω[0]'(List.length_pos_of_ne_nil hω)) :
    let a := ω[0]'(List.length_pos_of_ne_nil hω)
    let b := twoSymbolFlip hcard a
    (⟨[b] ++ List.replicate (ω.length + 1) a ++ [b], ω⟩ : MarkerPair A).IsSaturated := by
  have hn : 0 < ω.length := List.length_pos_of_ne_nil hω
  set L := ω.length
  set a := ω[0]'hn
  set b := twoSymbolFlip hcard a
  set α : List A := [b] ++ List.replicate (L + 1) a ++ [b]
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hk0
    have hz : k₀ = 0 := by omega
    subst hz
    exact hne rfl
  have hL2 : 2 ≤ L := by omega
  have hα_len : α.length = L + 3 := by
    simp only [α, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have hα_0 : α[0]'(by omega) = b := rfl
  have hα_mid : ∀ t (ht1 : 1 ≤ t) (ht2 : t ≤ L + 1), α[t]'(by omega) = a := by
    intro t ht1 ht2
    refine Option.some.inj ?_
    rw [← List.getElem?_eq_getElem]
    simp only [α]
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.length_cons, List.length_nil,
      List.getElem?_replicate]
    simp only [show t - 1 < L + 1 by omega, ↓reduceIte]
  have hα_last : α[L + 2]'(by omega) = b := by
    refine Option.some.inj ?_
    rw [← List.getElem?_eq_getElem]
    simp only [α]
    rw [List.getElem?_append_right (by simp)]
    have hsub : L + 2 - ([b] ++ List.replicate (L + 1) a).length = 0 := by simp
    rw [hsub]
    rfl
  rw [MarkerPair.isSaturated_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [MarkerPair.isHeadSaturatedAt_iff]
    dsimp only
    rcases i with ⟨i, hi⟩
    dsimp only at hi
    have hi_lt : i < L + 3 := by
      change i < α.length at hi
      omega
    by_cases hi0 : i = 0
    · left
      intro x hpre
      have hget := hpre.getElem hk₀
      have hrhs : (α.drop (i + 1) ++ [x] ++ ω)[k₀]'(by simp [hi0, hα_len]; omega) =
          α[1 + k₀]'(by omega) := by
        refine Option.some.inj ?_
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hi0, zero_add,
          List.getElem?_append_left (by simp [hα_len]; omega),
          List.getElem?_append_left (by simp [hα_len]; omega),
          List.getElem?_drop]
      rw [hrhs, hα_mid (1 + k₀) (by omega) (by omega)] at hget
      exact hne hget
    · by_cases hi1 : i = 1
      · left
        intro x hpre
        have hget := hpre.getElem hk₀
        have hrhs : (α.drop (i + 1) ++ [x] ++ ω)[k₀]'(by simp [hi1, hα_len]; omega) =
            α[2 + k₀]'(by omega) := by
          refine Option.some.inj ?_
          rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hi1,
            List.getElem?_append_left (by simp [hα_len]; omega),
            List.getElem?_append_left (by simp [hα_len]; omega),
            List.getElem?_drop]
        rw [hrhs, hα_mid (2 + k₀) (by omega) (by omega)] at hget
        exact hne hget
      · by_cases hi_mid : i ≤ L
        · right
          intro hsuf
          have htake_len : (α.take i).length = i := by simp [hα_len]; omega
          have hget := hsuf.getElem (by rw [htake_len]; omega : 0 < (α.take i).length)
          have hlhs : (α.take i)[0]'(by rw [htake_len]; omega) = α[0]'(by omega) :=
            List.getElem_take
          have hrhs : α[α.length - (α.take i).length + 0]'(by rw [htake_len, hα_len]; omega) =
              α[L + 3 - i]'(by omega) := by
            refine Option.some.inj ?_
            rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, htake_len, hα_len,
              add_zero]
          rw [hlhs, hrhs, hα_0, hα_mid (L + 3 - i) (by omega) (by omega)] at hget
          exact twoSymbolFlip_ne hcard a hget
        · by_cases hi_pen : i = L + 1
          · left
            intro x hpre
            have hget := hpre.getElem hn
            have hrhs : (α.drop (i + 1) ++ [x] ++ ω)[0]'(by simp [hi_pen, hα_len]) =
                α[L + 2]'(by omega) := by
              refine Option.some.inj ?_
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hi_pen,
                List.getElem?_append_left (by simp [hα_len]),
                List.getElem?_append_left (by simp [hα_len]),
                List.getElem?_drop]
            rw [hrhs, hα_last] at hget
            exact (twoSymbolFlip_ne hcard a).symm hget
          · have hi_last : i = L + 2 := by omega
            right
            intro hsuf
            have htake_len : (α.take i).length = L + 2 := by simp [hi_last, hα_len]
            have hget := hsuf.getElem (by rw [htake_len]; omega : L + 1 < (α.take i).length)
            have hlhs : (α.take i)[L + 1]'(by rw [htake_len]; omega) =
                α[L + 1]'(by omega) := List.getElem_take
            have hidx_last : α.length - (α.take i).length + (L + 1) = L + 2 := by
              rw [htake_len, hα_len]; omega
            have hrhs : α[α.length - (α.take i).length + (L + 1)]'(
                by rw [hidx_last]; omega) = α[L + 2]'(by omega) := by
              refine Option.some.inj ?_
              rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hidx_last]
            rw [hlhs, hrhs, hα_mid (L + 1) (by omega) (by omega), hα_last] at hget
            exact (twoSymbolFlip_ne hcard a).symm hget
  · rw [MarkerPair.isTailSaturatedAt_iff]
    dsimp only
    rcases j with ⟨j, hj⟩
    dsimp only at hj
    left
    intro x hsuf
    have hj_lt : j < L := hj
    have hget := hsuf.getElem (by simp [hα_len] : 0 < α.length)
    have htake_len : (ω.take j).length = j := by simp; omega
    have hidx_rhs : (α ++ [x] ++ ω.take j).length - α.length + 0 = 1 + j := by
      simp [htake_len, hα_len]; omega
    have hrhs : (α ++ [x] ++ ω.take j)[(α ++ [x] ++ ω.take j).length - α.length + 0]'(
        by simp [htake_len, hα_len]) = α[1 + j]'(by omega) := by
      refine Option.some.inj ?_
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hidx_rhs,
        List.getElem?_append_left (by simp [hα_len]; omega),
        List.getElem?_append_left (by omega)]
    rw [hrhs, hα_0, hα_mid (1 + j) (by omega) (by omega)] at hget
    exact twoSymbolFlip_ne hcard a hget

/-- For any nonempty finite word `ω : List A` over a two-symbol alphabet `A`, there exists a
head `α : List A` such that `⟨α, ω⟩` is saturated. -/
theorem exists_head_isSaturated {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {ω : List A} (hω : ω ≠ []) :
    ∃ α : List A, (⟨α, ω⟩ : MarkerPair A).IsSaturated := by
  classical
  have hn : 0 < ω.length := List.length_pos_of_ne_nil hω
  let a := ω[0]'hn
  by_cases hconst : ∀ k (hk : k < ω.length), ω[k] = a
  · exact ⟨[a, twoSymbolFlip hcard a], isSaturated_twoSymbol_pair_of_forall_eq hcard hω hconst⟩
  · push Not at hconst
    obtain ⟨k₀, hk₀, hne⟩ := hconst
    exact ⟨[twoSymbolFlip hcard a] ++ List.replicate (ω.length + 1) a ++ [twoSymbolFlip hcard a],
      isSaturated_completed_of_exists_ne hcard hω hk₀ hne⟩

/-- For any nonempty finite word `ω : List A` over a two-symbol alphabet `A`, there exists a
head `α : List A` such that `singleMarkerEndo hcard ⟨α, ω⟩` is an involution. -/
theorem exists_head_involutive_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ []) :
    ∃ α : List A, Involutive (singleMarkerEndo hcard ⟨α, ω⟩) :=
  let ⟨α, hsat⟩ := exists_head_isSaturated hcard hω
  ⟨α, involutive_singleMarkerEndo_of_isSaturated hcard hsat⟩

/-- For any nonempty finite word `ω : List A` over a two-symbol alphabet `A`, there exists a
head `α : List A` such that `singleMarkerEndo hcard ⟨α, ω⟩` is bijective. -/
theorem exists_head_bijective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ []) :
    ∃ α : List A, Bijective (singleMarkerEndo hcard ⟨α, ω⟩) :=
  let ⟨α, hsat⟩ := exists_head_isSaturated hcard hω
  ⟨α, (isSaturated_iff_bijective_singleMarkerEndo hcard ⟨α, ω⟩).mp hsat⟩

/-- For any nonempty finite word `ω : List A` over a discrete two-symbol alphabet `A`, there
exists a head `α : List A` realizing a full-shift automorphism `φ ∈ singleMarkerAutSet hcard`
whose underlying map is `singleMarkerEndo hcard ⟨α, ω⟩`. -/
theorem exists_head_mem_singleMarkerAutSet {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) {ω : List A} (hω : ω ≠ []) :
    ∃ (α : List A) (φ : FullShiftAut A ℤ),
      φ ∈ singleMarkerAutSet hcard ∧ ⇑φ.1 = singleMarkerEndo hcard ⟨α, ω⟩ := by
  obtain ⟨α, hsat⟩ := exists_head_isSaturated hcard hω
  refine ⟨α, singleMarkerAutOfSaturated hcard ⟨α, ω⟩ hsat,
    singleMarkerAutOfSaturated_mem_singleMarkerAutSet hcard ⟨α, ω⟩ hsat, funext fun c ↦ ?_⟩
  exact coe_singleMarkerAutOfSaturated hcard ⟨α, ω⟩ hsat c

/-- Dual completion: for any nonempty finite word `α : List A` over a two-symbol alphabet `A`,
there exists a tail `ω : List A` such that `⟨α, ω⟩` is saturated. -/
theorem exists_tail_isSaturated {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    {α : List A} (hα : α ≠ []) :
    ∃ ω : List A, (⟨α, ω⟩ : MarkerPair A).IsSaturated := by
  obtain ⟨β, hβ⟩ := exists_head_isSaturated hcard (by simpa using hα : α.reverse ≠ [])
  refine ⟨β.reverse, ?_⟩
  rw [← MarkerPair.isSaturated_rev_iff]
  have hrev : (⟨α, β.reverse⟩ : MarkerPair A).rev = ⟨β, α.reverse⟩ := by
    ext <;> simp [MarkerPair.rev_head, MarkerPair.rev_tail]
  rwa [hrev]

/-- Dual completion: for any nonempty finite word `α : List A` over a two-symbol alphabet `A`,
there exists a tail `ω : List A` such that `singleMarkerEndo hcard ⟨α, ω⟩` is an involution. -/
theorem exists_tail_involutive_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {α : List A} (hα : α ≠ []) :
    ∃ ω : List A, Involutive (singleMarkerEndo hcard ⟨α, ω⟩) :=
  let ⟨ω, hsat⟩ := exists_tail_isSaturated hcard hα
  ⟨ω, involutive_singleMarkerEndo_of_isSaturated hcard hsat⟩

/-- Dual completion: for any nonempty finite word `α : List A` over a two-symbol alphabet `A`,
there exists a tail `ω : List A` such that `singleMarkerEndo hcard ⟨α, ω⟩` is bijective. -/
theorem exists_tail_bijective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) {α : List A} (hα : α ≠ []) :
    ∃ ω : List A, Bijective (singleMarkerEndo hcard ⟨α, ω⟩) :=
  let ⟨ω, hsat⟩ := exists_tail_isSaturated hcard hα
  ⟨ω, (isSaturated_iff_bijective_singleMarkerEndo hcard ⟨α, ω⟩).mp hsat⟩

/-- Dual completion: for any nonempty finite word `α : List A` over a discrete two-symbol
alphabet `A`, there exists a tail `ω : List A` realizing a full-shift automorphism
`φ ∈ singleMarkerAutSet hcard` whose underlying map is `singleMarkerEndo hcard ⟨α, ω⟩`. -/
theorem exists_tail_mem_singleMarkerAutSet {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Fintype A] (hcard : Fintype.card A = 2) {α : List A} (hα : α ≠ []) :
    ∃ (ω : List A) (φ : FullShiftAut A ℤ),
      φ ∈ singleMarkerAutSet hcard ∧ ⇑φ.1 = singleMarkerEndo hcard ⟨α, ω⟩ := by
  obtain ⟨ω, hsat⟩ := exists_tail_isSaturated hcard hα
  refine ⟨ω, singleMarkerAutOfSaturated hcard ⟨α, ω⟩ hsat,
    singleMarkerAutOfSaturated_mem_singleMarkerAutSet hcard ⟨α, ω⟩ hsat, funext fun c ↦ ?_⟩
  exact coe_singleMarkerAutOfSaturated hcard ⟨α, ω⟩ hsat c

end SaturatedCompletions

/-! ### 3. Non-bijective prefix and suffix extensions -/

section NonBijectiveExtensions

/-- For any finite words `α, ω : List A` over a nonempty alphabet `A`, there exists a prefix
`γ : List A` such that `⟨γ ++ α, ω⟩` is not saturated. -/
theorem exists_head_prefix_not_isSaturated {A : Type*} [Nonempty A] (α ω : List A) :
    ∃ γ : List A, ¬ (⟨γ ++ α, ω⟩ : MarkerPair A).IsSaturated := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  by_cases hω : ω = []
  · subst hω
    exact ⟨[a₀], not_isSaturated_emptyTail (by simp)⟩
  · refine ⟨[a₀] ++ ω, fun hsat ↦ ?_⟩
    let m : MarkerPair A := ⟨([a₀] ++ ω) ++ α, ω⟩
    let i : Fin m.head.length := ⟨0, by simp [m]⟩
    have hi : m.IsHeadSaturatedAt i := (MarkerPair.isSaturated_iff.mp hsat).1 i
    rw [MarkerPair.isHeadSaturatedAt_iff] at hi
    rcases hi with hno | hno
    · have hdrop : m.head.drop (i.1 + 1) = ω ++ α := by simp [m, i]
      have hpre : m.tail <+: m.head.drop (i.1 + 1) ++ [a₀] ++ m.tail := by
        rw [hdrop]
        simp only [m, List.append_assoc]
        exact List.prefix_append _ _
      exact hno a₀ hpre
    · have htake : m.head.take i.1 = [] := rfl
      rw [htake] at hno
      exact hno List.nil_suffix

/-- For any finite words `α, ω : List A` over a two-symbol alphabet `A`, there exists a prefix
`γ : List A` such that `singleMarkerEndo hcard ⟨γ ++ α, ω⟩` is not injective. -/
theorem exists_head_prefix_not_injective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (α ω : List A) :
    ∃ γ : List A, ¬ Injective (singleMarkerEndo hcard ⟨γ ++ α, ω⟩) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨γ, hγ⟩ := exists_head_prefix_not_isSaturated α ω
  exact ⟨γ, not_injective_singleMarkerEndo_of_not_isSaturated hcard hγ⟩

/-- For any finite words `α, ω : List A` over a two-symbol alphabet `A`, there exists a prefix
`γ : List A` such that `singleMarkerEndo hcard ⟨γ ++ α, ω⟩` is not bijective. -/
theorem exists_head_prefix_not_bijective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (α ω : List A) :
    ∃ γ : List A, ¬ Bijective (singleMarkerEndo hcard ⟨γ ++ α, ω⟩) :=
  let ⟨γ, hγ⟩ := exists_head_prefix_not_injective_singleMarkerEndo hcard α ω
  ⟨γ, fun h ↦ hγ h.1⟩

/-- Dual extension: for any finite words `α, ω : List A` over a nonempty alphabet `A`, there
exists a suffix `γ : List A` such that `⟨α, ω ++ γ⟩` is not saturated. -/
theorem exists_tail_suffix_not_isSaturated {A : Type*} [Nonempty A] (α ω : List A) :
    ∃ γ : List A, ¬ (⟨α, ω ++ γ⟩ : MarkerPair A).IsSaturated := by
  obtain ⟨γ', hγ'⟩ := exists_head_prefix_not_isSaturated ω.reverse α.reverse
  refine ⟨γ'.reverse, ?_⟩
  rw [← MarkerPair.isSaturated_rev_iff]
  have hrev : (⟨α, ω ++ γ'.reverse⟩ : MarkerPair A).rev = ⟨γ' ++ ω.reverse, α.reverse⟩ := by
    ext <;> simp [MarkerPair.rev_head, MarkerPair.rev_tail]
  rwa [hrev]

/-- Dual extension: for any finite words `α, ω : List A` over a two-symbol alphabet `A`, there
exists a suffix `γ : List A` such that `singleMarkerEndo hcard ⟨α, ω ++ γ⟩` is not injective. -/
theorem exists_tail_suffix_not_injective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (α ω : List A) :
    ∃ γ : List A, ¬ Injective (singleMarkerEndo hcard ⟨α, ω ++ γ⟩) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨γ, hγ⟩ := exists_tail_suffix_not_isSaturated α ω
  exact ⟨γ, not_injective_singleMarkerEndo_of_not_isSaturated hcard hγ⟩

/-- Dual extension: for any finite words `α, ω : List A` over a two-symbol alphabet `A`, there
exists a suffix `γ : List A` such that `singleMarkerEndo hcard ⟨α, ω ++ γ⟩` is not bijective. -/
theorem exists_tail_suffix_not_bijective_singleMarkerEndo {A : Type*} [Fintype A]
    (hcard : Fintype.card A = 2) (α ω : List A) :
    ∃ γ : List A, ¬ Bijective (singleMarkerEndo hcard ⟨α, ω ++ γ⟩) :=
  let ⟨γ, hγ⟩ := exists_tail_suffix_not_injective_singleMarkerEndo hcard α ω
  ⟨γ, fun h ↦ hγ h.1⟩

end NonBijectiveExtensions

/-! ### 4. `B*BABBAA`, `*`-conjugation, and Arai's eight single marker automorphisms -/

section ConcreteAndAraiMarkers

/-- Using `false` for `A` and `true` for `B`, the marker pair `B*BABBAA` is saturated. -/
theorem isSaturated_b_babbaa_bool :
    (⟨[true], [true, false, true, true, false, false]⟩ : MarkerPair Bool).IsSaturated := by
  decide

/-- The single marker endomorphism `B*BABBAA` on `ℤ → Bool` is an involution. -/
theorem involutive_singleMarkerEndo_b_babbaa_bool :
    Involutive (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, true, true, false, false]⟩) :=
  involutive_singleMarkerEndo_of_isSaturated _ isSaturated_b_babbaa_bool

/-- The single marker endomorphism `B*BABBAA` on `ℤ → Bool` is bijective. -/
theorem bijective_singleMarkerEndo_b_babbaa_bool :
    Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, true, true, false, false]⟩) :=
  (isSaturated_iff_bijective_singleMarkerEndo _ _).mp isSaturated_b_babbaa_bool

/-- The single marker endomorphism `B*BABBAA` yields a single marker automorphism in
`singleMarkerAutSet`. -/
theorem bBabbaaAut_mem_singleMarkerAutSet :
    singleMarkerAutOfSaturated (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, true, true, false, false]⟩ isSaturated_b_babbaa_bool ∈
      singleMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  singleMarkerAutOfSaturated_mem_singleMarkerAutSet _ _ isSaturated_b_babbaa_bool

private lemma singleMarkerEndo_empty_match {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (c : ℤ → A) (k : ℤ) :
    singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A) c k = twoSymbolFlip hcard (c k) :=
  singleMarkerEndo_of_matchesAt hcard
    (MarkerPair.matchesAt_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩)

private lemma matchesAt_map_twoSymbolFlip_iff {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) (c : ℤ → A) (l : ℤ) :
    (⟨m.head.map (twoSymbolFlip hcard), m.tail.map (twoSymbolFlip hcard)⟩ : MarkerPair A).MatchesAt
        c l ↔
      m.MatchesAt (singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A) c) l := by
  rw [MarkerPair.matchesAt_iff, MarkerPair.matchesAt_iff]
  dsimp only
  constructor
  · rintro ⟨hh, ht⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hh ⟨i.1, by simp [i.2]⟩
      simp only [List.length_map, List.getElem_map] at hi
      rw [singleMarkerEndo_empty_match, hi, twoSymbolFlip_twoSymbolFlip]
    · have hj := ht ⟨j.1, by simp [j.2]⟩
      simp only [List.getElem_map] at hj
      rw [singleMarkerEndo_empty_match, hj, twoSymbolFlip_twoSymbolFlip]
  · rintro ⟨hh, ht⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hh ⟨i.1, by simpa using i.2⟩
      rw [singleMarkerEndo_empty_match] at hi
      simp only [List.length_map, List.getElem_map]
      rw [← hi, twoSymbolFlip_twoSymbolFlip]
    · have hj := ht ⟨j.1, by simpa using j.2⟩
      rw [singleMarkerEndo_empty_match] at hj
      simp only [List.getElem_map]
      rw [← hj, twoSymbolFlip_twoSymbolFlip]

/-- Conjugating a single marker endomorphism `singleMarkerEndo hcard m` by the unconditional
symbol-flip marker `*` (`⟨[], []⟩`) flips every letter in the head and tail of `m`. -/
theorem singleMarkerEndo_conj_empty {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    singleMarkerEndo hcard ⟨[], []⟩ ∘ singleMarkerEndo hcard m ∘ singleMarkerEndo hcard ⟨[], []⟩ =
      singleMarkerEndo hcard
        ⟨m.head.map (twoSymbolFlip hcard), m.tail.map (twoSymbolFlip hcard)⟩ := by
  funext c l
  rw [comp_apply, comp_apply, singleMarkerEndo_empty_match]
  by_cases hm : m.MatchesAt (singleMarkerEndo hcard ⟨[], []⟩ c) l
  · have hm' : (⟨m.head.map (twoSymbolFlip hcard), m.tail.map (twoSymbolFlip hcard)⟩ :
        MarkerPair A).MatchesAt c l := (matchesAt_map_twoSymbolFlip_iff hcard m c l).mpr hm
    rw [singleMarkerEndo_of_matchesAt hcard hm, singleMarkerEndo_of_matchesAt hcard hm',
      singleMarkerEndo_empty_match, twoSymbolFlip_twoSymbolFlip]
  · have hm' : ¬ (⟨m.head.map (twoSymbolFlip hcard), m.tail.map (twoSymbolFlip hcard)⟩ :
        MarkerPair A).MatchesAt c l := by
      rwa [matchesAt_map_twoSymbolFlip_iff hcard m c l]
    rw [singleMarkerEndo_of_not_matchesAt hcard hm, singleMarkerEndo_of_not_matchesAt hcard hm',
      singleMarkerEndo_empty_match, twoSymbolFlip_twoSymbolFlip]

/-- Flipping all head and tail letters of a marker pair `m` preserves bijectivity of
`singleMarkerEndo`. -/
theorem bijective_singleMarkerEndo_flip_iff {A : Type*} [Fintype A] (hcard : Fintype.card A = 2)
    (m : MarkerPair A) :
    Bijective (singleMarkerEndo hcard
        ⟨m.head.map (twoSymbolFlip hcard), m.tail.map (twoSymbolFlip hcard)⟩) ↔
      Bijective (singleMarkerEndo hcard m) := by
  rw [← singleMarkerEndo_conj_empty hcard m]
  have hflip : Bijective (singleMarkerEndo hcard (⟨[], []⟩ : MarkerPair A)) :=
    Involutive.bijective fun c ↦ funext fun l ↦ by
      rw [singleMarkerEndo_empty_match, singleMarkerEndo_empty_match, twoSymbolFlip_twoSymbolFlip]
  constructor
  · intro h
    have heq : singleMarkerEndo hcard m =
        singleMarkerEndo hcard ⟨[], []⟩ ∘
          (singleMarkerEndo hcard ⟨[], []⟩ ∘ singleMarkerEndo hcard m ∘
            singleMarkerEndo hcard ⟨[], []⟩) ∘
          singleMarkerEndo hcard ⟨[], []⟩ := by
      funext c l
      simp only [comp_apply, singleMarkerEndo_empty_match, twoSymbolFlip_twoSymbolFlip]
      congr 2
      funext k
      rw [singleMarkerEndo_empty_match, singleMarkerEndo_empty_match, twoSymbolFlip_twoSymbolFlip]
    rw [heq]
    exact hflip.comp (h.comp hflip)
  · intro h
    exact hflip.comp (h.comp hflip)

/-- Explicit list of Arai's eight single marker pairs over `Bool` (`false` for `A`, `true` for
`B`): `A*BA`, `B*BAA`, `BA*BA`, `AAB*BAA`, together with their `*`-conjugates `B*AB`, `A*ABB`,
`AB*AB`, and `BBA*ABB`. -/
def araiMarkers8 : List (MarkerPair Bool) :=
  [ ⟨[false], [true, false]⟩
  , ⟨[true], [true, false, false]⟩
  , ⟨[true, false], [true, false]⟩
  , ⟨[false, false, true], [true, false, false]⟩
  , ⟨[true], [false, true]⟩
  , ⟨[false], [false, true, true]⟩
  , ⟨[false, true], [false, true]⟩
  , ⟨[true, true, false], [false, true, true]⟩
  ]

/-- Definitional expansion of `araiMarkers8`. -/
theorem araiMarkers8_def :
    araiMarkers8 =
      [ ⟨[false], [true, false]⟩
      , ⟨[true], [true, false, false]⟩
      , ⟨[true, false], [true, false]⟩
      , ⟨[false, false, true], [true, false, false]⟩
      , ⟨[true], [false, true]⟩
      , ⟨[false], [false, true, true]⟩
      , ⟨[false, true], [false, true]⟩
      , ⟨[true, true, false], [false, true, true]⟩
      ] := rfl

/-- `araiMarkers8` contains no duplicate marker pairs. -/
theorem araiMarkers8_nodup : araiMarkers8.Nodup := by
  decide

/-- `araiMarkers8` has length `8`. -/
theorem araiMarkers8_length : araiMarkers8.length = 8 := rfl

/-- Every marker pair in `araiMarkers8` is saturated. -/
theorem forall_mem_araiMarkers8_isSaturated : ∀ m ∈ araiMarkers8, m.IsSaturated := by
  decide

/-- Every marker pair in `araiMarkers8` defines a bijective single marker endomorphism on
`ℤ → Bool`. -/
theorem forall_mem_araiMarkers8_bijective :
    ∀ m ∈ araiMarkers8,
      Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2) m) :=
  fun m hm ↦ (isSaturated_iff_bijective_singleMarkerEndo _ m).mp
    (forall_mem_araiMarkers8_isSaturated m hm)

/-- Every marker pair in `araiMarkers8` defines a full-shift automorphism in
`singleMarkerAutSet`. -/
theorem forall_mem_araiMarkers8_mem_singleMarkerAutSet :
    ∀ m ∈ araiMarkers8,
      ∃ φ ∈ singleMarkerAutSet (by decide : Fintype.card Bool = 2),
        ⇑φ.1 = singleMarkerEndo (by decide : Fintype.card Bool = 2) m := fun m hm ↦
  ⟨singleMarkerAutOfSaturated _ m (forall_mem_araiMarkers8_isSaturated m hm),
    singleMarkerAutOfSaturated_mem_singleMarkerAutSet _ m
      (forall_mem_araiMarkers8_isSaturated m hm),
    funext fun c ↦ coe_singleMarkerAutOfSaturated _ m
      (forall_mem_araiMarkers8_isSaturated m hm) c⟩

end ConcreteAndAraiMarkers

/-! ### 5. Exhaustive classification of small single marker automorphisms over `Bool` -/

section SmallMarkerClassification

/-- Explicit list of all `30` single marker automorphisms over `Bool` (`false` for `A`, `true` for
`B`) with `1 ≤ head.length ≤ 2` and `1 ≤ tail.length ≤ 3`. -/
def smallMarkers30List : List (MarkerPair Bool) :=
  [ ⟨[false], [true, false]⟩
  , ⟨[false], [true, true, false]⟩
  , ⟨[false], [false, true, true]⟩
  , ⟨[true], [false, true]⟩
  , ⟨[true], [true, false, false]⟩
  , ⟨[true], [false, false, true]⟩
  , ⟨[false, false], [true, false]⟩
  , ⟨[false, false], [true, false, false]⟩
  , ⟨[false, false], [true, true, false]⟩
  , ⟨[false, false], [true, false, true]⟩
  , ⟨[false, false], [false, true, true]⟩
  , ⟨[true, false], [true]⟩
  , ⟨[true, false], [true, false]⟩
  , ⟨[true, false], [true, true]⟩
  , ⟨[true, false], [true, true, false]⟩
  , ⟨[true, false], [false, false, true]⟩
  , ⟨[true, false], [false, true, true]⟩
  , ⟨[true, false], [true, true, true]⟩
  , ⟨[false, true], [false]⟩
  , ⟨[false, true], [false, false]⟩
  , ⟨[false, true], [false, true]⟩
  , ⟨[false, true], [false, false, false]⟩
  , ⟨[false, true], [true, false, false]⟩
  , ⟨[false, true], [true, true, false]⟩
  , ⟨[false, true], [false, false, true]⟩
  , ⟨[true, true], [false, true]⟩
  , ⟨[true, true], [true, false, false]⟩
  , ⟨[true, true], [false, true, false]⟩
  , ⟨[true, true], [false, false, true]⟩
  , ⟨[true, true], [false, true, true]⟩
  ]

/-- Definitional expansion of `smallMarkers30List`. -/
theorem smallMarkers30List_def :
    smallMarkers30List =
      [ ⟨[false], [true, false]⟩
      , ⟨[false], [true, true, false]⟩
      , ⟨[false], [false, true, true]⟩
      , ⟨[true], [false, true]⟩
      , ⟨[true], [true, false, false]⟩
      , ⟨[true], [false, false, true]⟩
      , ⟨[false, false], [true, false]⟩
      , ⟨[false, false], [true, false, false]⟩
      , ⟨[false, false], [true, true, false]⟩
      , ⟨[false, false], [true, false, true]⟩
      , ⟨[false, false], [false, true, true]⟩
      , ⟨[true, false], [true]⟩
      , ⟨[true, false], [true, false]⟩
      , ⟨[true, false], [true, true]⟩
      , ⟨[true, false], [true, true, false]⟩
      , ⟨[true, false], [false, false, true]⟩
      , ⟨[true, false], [false, true, true]⟩
      , ⟨[true, false], [true, true, true]⟩
      , ⟨[false, true], [false]⟩
      , ⟨[false, true], [false, false]⟩
      , ⟨[false, true], [false, true]⟩
      , ⟨[false, true], [false, false, false]⟩
      , ⟨[false, true], [true, false, false]⟩
      , ⟨[false, true], [true, true, false]⟩
      , ⟨[false, true], [false, false, true]⟩
      , ⟨[true, true], [false, true]⟩
      , ⟨[true, true], [true, false, false]⟩
      , ⟨[true, true], [false, true, false]⟩
      , ⟨[true, true], [false, false, true]⟩
      , ⟨[true, true], [false, true, true]⟩
      ] := rfl

/-- `smallMarkers30List` contains no duplicate marker pairs. -/
theorem smallMarkers30List_nodup : smallMarkers30List.Nodup := by
  decide

/-- Finset of all `30` nonempty-head, nonempty-tail single marker automorphisms over `Bool` with
`head.length ≤ 2` and `tail.length ≤ 3`. -/
def smallMarkers30 : Finset (MarkerPair Bool) :=
  smallMarkers30List.toFinset

/-- Definitional expansion of `smallMarkers30`. -/
theorem smallMarkers30_def : smallMarkers30 = smallMarkers30List.toFinset := rfl

private theorem mem_smallMarkers30_iff_mem_list {m : MarkerPair Bool} :
    m ∈ smallMarkers30 ↔ m ∈ smallMarkers30List := by
  rw [smallMarkers30_def, List.mem_toFinset]

/-- `smallMarkers30` has cardinality `30`. -/
theorem smallMarkers30_card : smallMarkers30.card = 30 := by
  rw [smallMarkers30_def, List.toFinset_card_of_nodup smallMarkers30List_nodup]
  rfl

/-- Including the unconditional flip `⟨[], []⟩` with `smallMarkers30` yields `31` markers. -/
theorem card_insert_empty_smallMarkers30 :
    (insert (⟨[], []⟩ : MarkerPair Bool) smallMarkers30).card = 31 := by
  have hnot : (⟨[], []⟩ : MarkerPair Bool) ∉ smallMarkers30 := by
    rw [mem_smallMarkers30_iff_mem_list]
    decide
  rw [Finset.card_insert_of_notMem hnot, smallMarkers30_card]

/-- The `7` Boolean words of length at most `2`. -/
def headsLe2 : List (List Bool) :=
  [[], [false], [true], [false, false], [false, true], [true, false], [true, true]]

/-- Definitional expansion of `headsLe2`. -/
theorem headsLe2_def :
    headsLe2 =
      [[], [false], [true], [false, false], [false, true], [true, false], [true, true]] := rfl

/-- The `15` Boolean words of length at most `3`. -/
def tailsLe3 : List (List Bool) :=
  [ [], [false], [true]
  , [false, false], [false, true], [true, false], [true, true]
  , [false, false, false], [false, false, true], [false, true, false], [false, true, true]
  , [true, false, false], [true, false, true], [true, true, false], [true, true, true]
  ]

/-- Definitional expansion of `tailsLe3`. -/
theorem tailsLe3_def :
    tailsLe3 =
      [ [], [false], [true]
      , [false, false], [false, true], [true, false], [true, true]
      , [false, false, false], [false, false, true], [false, true, false], [false, true, true]
      , [true, false, false], [true, false, true], [true, true, false], [true, true, true]
      ] := rfl

/-- Membership in `headsLe2` characterizes Boolean lists of length at most `2`. -/
@[simp, grind =]
theorem mem_headsLe2_iff {α : List Bool} : α ∈ headsLe2 ↔ α.length ≤ 2 := by
  constructor
  · exact (by decide : ∀ w ∈ headsLe2, w.length ≤ 2) α
  · intro h
    rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · decide
    · cases a <;> decide
    · cases a <;> cases b <;> decide
    · simp only [List.length_cons] at h
      omega

/-- Membership in `tailsLe3` characterizes Boolean lists of length at most `3`. -/
@[simp, grind =]
theorem mem_tailsLe3_iff {ω : List Bool} : ω ∈ tailsLe3 ↔ ω.length ≤ 3 := by
  constructor
  · exact (by decide : ∀ w ∈ tailsLe3, w.length ≤ 3) ω
  · intro h
    rcases ω with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · decide
    · cases a <;> decide
    · cases a <;> cases b <;> decide
    · cases a <;> cases b <;> cases c <;> decide
    · simp only [List.length_cons] at h
      omega

private theorem mem_headsLe2_tail_iff {α : List Bool} :
    α ∈ headsLe2.tail ↔ 1 ≤ α.length ∧ α.length ≤ 2 := by
  have hcons : headsLe2 = [] :: headsLe2.tail := rfl
  constructor
  · intro h
    have hmem : α ∈ headsLe2 := hcons ▸ List.mem_cons_of_mem [] h
    exact ⟨(by decide : ∀ w ∈ headsLe2.tail, 1 ≤ w.length) α h, mem_headsLe2_iff.mp hmem⟩
  · rintro ⟨h1, h2⟩
    have hmem : α ∈ headsLe2 := mem_headsLe2_iff.mpr h2
    rw [hcons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp at h1
    · exact htail

private theorem mem_tailsLe3_tail_iff {ω : List Bool} :
    ω ∈ tailsLe3.tail ↔ 1 ≤ ω.length ∧ ω.length ≤ 3 := by
  have hcons : tailsLe3 = [] :: tailsLe3.tail := rfl
  constructor
  · intro h
    have hmem : ω ∈ tailsLe3 := hcons ▸ List.mem_cons_of_mem [] h
    exact ⟨(by decide : ∀ w ∈ tailsLe3.tail, 1 ≤ w.length) ω h, mem_tailsLe3_iff.mp hmem⟩
  · rintro ⟨h1, h2⟩
    have hmem : ω ∈ tailsLe3 := mem_tailsLe3_iff.mpr h2
    rw [hcons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp at h1
    · exact htail

private theorem forall_mem_small31_pairs_isSaturated_iff :
    ∀ p ∈ headsLe2 ×ˢ tailsLe3,
      (⟨p.1, p.2⟩ : MarkerPair Bool).IsSaturated ↔
        (⟨p.1, p.2⟩ : MarkerPair Bool) ∈ (⟨[], []⟩ : MarkerPair Bool) :: smallMarkers30List := by
  decide

private theorem forall_mem_small30_pairs_isSaturated_iff :
    ∀ p ∈ headsLe2.tail ×ˢ tailsLe3.tail,
      (⟨p.1, p.2⟩ : MarkerPair Bool).IsSaturated ↔
        (⟨p.1, p.2⟩ : MarkerPair Bool) ∈ smallMarkers30List := by
  decide

/-- Exhaustive classification of all bijective single marker endomorphisms on `Bool` with head
length at most `2` and tail length at most `3` (all `31` saturated pairs, consisting of `*`
together with `smallMarkers30`). -/
theorem mem_smallMarkers31_iff {m : MarkerPair Bool}
    (hh : m.head.length ≤ 2) (ht : m.tail.length ≤ 3) :
    Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2) m) ↔
      m ∈ insert (⟨[], []⟩ : MarkerPair Bool) smallMarkers30 := by
  rw [← isSaturated_iff_bijective_singleMarkerEndo]
  have hpair : (m.head, m.tail) ∈ headsLe2 ×ˢ tailsLe3 :=
    List.mem_product.mpr ⟨mem_headsLe2_iff.mpr hh, mem_tailsLe3_iff.mpr ht⟩
  have hsat := forall_mem_small31_pairs_isSaturated_iff (m.head, m.tail) hpair
  change m.IsSaturated ↔ m ∈ (⟨[], []⟩ : MarkerPair Bool) :: smallMarkers30List at hsat
  rw [hsat, List.mem_cons, Finset.mem_insert, mem_smallMarkers30_iff_mem_list]

/-- Exhaustive classification of all bijective single marker endomorphisms on `Bool` with
`1 ≤ m.head.length ≤ 2` and `1 ≤ m.tail.length ≤ 3`: these are precisely the `30` marker pairs
in `smallMarkers30`. -/
theorem mem_smallMarkers30_iff {m : MarkerPair Bool}
    (hh1 : 1 ≤ m.head.length) (hh2 : m.head.length ≤ 2)
    (ht1 : 1 ≤ m.tail.length) (ht2 : m.tail.length ≤ 3) :
    Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2) m) ↔
      m ∈ smallMarkers30 := by
  rw [← isSaturated_iff_bijective_singleMarkerEndo]
  have hpair : (m.head, m.tail) ∈ headsLe2.tail ×ˢ tailsLe3.tail :=
    List.mem_product.mpr
      ⟨mem_headsLe2_tail_iff.mpr ⟨hh1, hh2⟩, mem_tailsLe3_tail_iff.mpr ⟨ht1, ht2⟩⟩
  have hsat := forall_mem_small30_pairs_isSaturated_iff (m.head, m.tail) hpair
  change m.IsSaturated ↔ m ∈ smallMarkers30List at hsat
  rw [hsat, mem_smallMarkers30_iff_mem_list]

end SmallMarkerClassification

end SymbolicDynamics.FullShift
