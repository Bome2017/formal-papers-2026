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
public import Papers.arxiv_2601_13944.RainbowP5Structure
public import Papers.arxiv_2601_13944.RainbowP5Induction
public import Papers.arxiv_2601_13944.RainbowP5Extraction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Gallai–Ramsey Numbers for Rainbow $P_5$ and $\ell$-Connected Graphs ($\ell \in \{2, 3, 4\}$)

Formalization of exact values and bounds for $\mathrm{gr}_k(P_5 : \mathcal{F}^\ell)$ for
$\ell \in \{2, 3, 4\}$, proved strictly under standard Lean axioms.

## Main declarations

- `2`-connected graphs (`ℓ = 2`): `forall_rainbow_or_vertexConnected_three_two`,
  `gallaiRamseyConnectivity_three_pathGraph_five_two`,
  `gallaiRamseyConnectivity_four_pathGraph_five_two`,
  `gallaiRamseyConnectivity_five_pathGraph_five_two`,
  `gallaiRamseyConnectivity_six_pathGraph_five_two`,
  `gallaiRamseyConnectivity_seven_le_pathGraph_five_two`, and
  `gallaiRamseyConnectivity_pathGraph_five_two_eq`.
- `3`-connected graphs (`ℓ = 3`): `gallaiRamseyConnectivity_three_pathGraph_five_three_bounds`,
  `gallaiRamseyConnectivity_four_pathGraph_five_three`,
  `gallaiRamseyConnectivity_five_pathGraph_five_three`,
  `gallaiRamseyConnectivity_six_pathGraph_five_three`,
  `gallaiRamseyConnectivity_seven_le_pathGraph_five_three`, and
  `gallaiRamseyConnectivity_pathGraph_five_three_eq`.
- `4`-connected graphs (`ℓ = 4`): `gallaiRamseyConnectivity_three_pathGraph_five_four_bounds`,
  `gallaiRamseyConnectivity_four_pathGraph_five_four`,
  `gallaiRamseyConnectivity_five_pathGraph_five_four`,
  `gallaiRamseyConnectivity_six_pathGraph_five_four`,
  `gallaiRamseyConnectivity_seven_le_pathGraph_five_four`, and
  `gallaiRamseyConnectivity_pathGraph_five_four_eq`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944v1`):
- Section 2, Theorem 2.2 (`\label{Tm:l=2}`, lines 168–202):
  `forall_rainbow_or_vertexConnected_three_two` through
  `gallaiRamseyConnectivity_pathGraph_five_two_eq`.
- Section 2, line 204 and Theorem 2.3 (`\label{th-F3}`, lines 204–229):
  `gallaiRamseyConnectivity_three_pathGraph_five_three_bounds` through
  `gallaiRamseyConnectivity_pathGraph_five_three_eq`.
- Section 2, line 231 and Theorem 2.4 (lines 231–258):
  `gallaiRamseyConnectivity_three_pathGraph_five_four_bounds` through
  `gallaiRamseyConnectivity_pathGraph_five_four_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Arithmetic, $K_4$, Type-`(e)`, and Nearly Monochromatic Constructions -/

section SmallHelpers

private lemma two_mul_choose_two_small (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma basicLowerBound_three_eq : basicLowerBound 3 = 3 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]; exact ⟨by decide, by decide⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have h3 : (2 : ℕ).choose 2 = 1 := by decide
    omega

private lemma basicLowerBound_eq_four_of_le {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) :
    basicLowerBound k = 4 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]
    have h4 : (4 : ℕ).choose 2 = 6 := by decide
    exact ⟨by decide, by omega⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    omega

private lemma five_le_basicLowerBound_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    5 ≤ basicLowerBound k := by
  by_contra! hlt
  have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
  have h4 : (4 : ℕ).choose 2 = 6 := by decide
  omega

private def k4ColNat (k : ℕ) (x y : Fin 4) : ℕ :=
  let a := min x.1 y.1
  let b := max x.1 y.1
  if k = 4 then
    if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 0
    else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 1
    else if a = 0 ∧ b = 3 then 2
    else 3
  else if k = 5 then
    if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 0
    else if a = 0 ∧ b = 2 then 1
    else if a = 1 ∧ b = 3 then 2
    else if a = 0 ∧ b = 3 then 3
    else 4
  else
    if a = 0 ∧ b = 1 then 0
    else if a = 2 ∧ b = 3 then 1
    else if a = 0 ∧ b = 2 then 2
    else if a = 1 ∧ b = 3 then 3
    else if a = 0 ∧ b = 3 then 4
    else 5

private lemma k4ColNat_symm (k : ℕ) (x y : Fin 4) : k4ColNat k x y = k4ColNat k y x := by
  dsimp only [k4ColNat]
  rw [min_comm x.1 y.1, max_comm x.1 y.1]

private lemma k4ColNat_lt {k : ℕ} (hk4 : 4 ≤ k) (x y : Fin 4) : k4ColNat k x y < k := by
  dsimp only [k4ColNat]
  split_ifs <;> omega

private def k4Coloring {k : ℕ} (hk4 : 4 ≤ k) : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin k) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ ⟨k4ColNat k x y, k4ColNat_lt hk4 x y⟩)
    (fun x y _ ↦ Fin.ext (k4ColNat_symm k y x))

private lemma k4Coloring_get_val {k : ℕ} (hk4 : 4 ≤ k) {x y : Fin 4} (h : x ≠ y) :
    ((k4Coloring hk4).get x y h).1 = k4ColNat k x y :=
  rfl

private lemma exists_k4_avoiding {k ℓ : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) (hℓ : 2 ≤ ℓ) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin k),
      IsExactEdgeLabeling C ∧
      ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  refine ⟨k4Coloring hk4, ?_,
    not_hasRainbowCopy_pathGraph_five_of_card_le_four (by simp only [Fintype.card_fin]; decide),
    ?_⟩
  · rw [isExactEdgeLabeling_top_iff]
    intro c
    have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk_cases with rfl | rfl | rfl <;> fin_cases c <;>
      first
      | exact ⟨0, 1, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
      | exact ⟨2, 3, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
      | exact ⟨0, 2, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
      | exact ⟨1, 3, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
      | exact ⟨0, 3, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
      | exact ⟨1, 2, by decide, Fin.ext (by rw [k4Coloring_get_val]; decide)⟩
  · rw [hasMonochromaticFamilyCopy_iff]
    rintro ⟨i, m, H, hH, ⟨f⟩⟩
    rw [vertexConnectedFamily_iff] at hH
    have h3 : 3 ≤ H.edgeFinset.card := three_le_card_edgeFinset_of_isVertexConnected_two hℓ hH
    have hle : H.edgeFinset.card ≤ ((k4Coloring hk4).labelGraph i).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective
    have hbound : ∃ e₁ e₂ : Sym2 (Fin 4),
        ∀ x y : Fin 4, x ≠ y → k4ColNat k x y = i.1 → s(x, y) = e₁ ∨ s(x, y) = e₂ := by
      have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk_cases with rfl | rfl | rfl <;> fin_cases i <;>
        first
        | exact ⟨s(0, 1), s(0, 1), by decide⟩ | exact ⟨s(2, 3), s(2, 3), by decide⟩
        | exact ⟨s(0, 2), s(0, 2), by decide⟩ | exact ⟨s(1, 3), s(1, 3), by decide⟩
        | exact ⟨s(0, 3), s(0, 3), by decide⟩ | exact ⟨s(1, 2), s(1, 2), by decide⟩
        | exact ⟨s(0, 1), s(2, 3), by decide⟩ | exact ⟨s(0, 2), s(1, 3), by decide⟩
    obtain ⟨e₁, e₂, he⟩ := hbound
    have hsub : ((k4Coloring hk4).labelGraph i).edgeFinset ⊆
        ({e₁, e₂} : Finset (Sym2 (Fin 4))) := by
      intro ed hed
      induction ed using Sym2.inductionOn with | hf x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hed
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact he x y hed.1 (congrArg Fin.val hed.2)
    have h2 : ((k4Coloring hk4).labelGraph i).edgeFinset.card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

private def typeEColFun (x y : ℕ) : Fin 4 :=
  let a := min x y
  let b := max x y
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 1
  else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 2
  else if (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) then 3
  else 0

private lemma typeEColFun_symm (x y : ℕ) : typeEColFun x y = typeEColFun y x := by
  dsimp only [typeEColFun]
  rw [min_comm x y, max_comm x y]

private def smallTypeEColoring (n : ℕ) : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 4) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ typeEColFun x.1 y.1)
    (fun x y _ ↦ typeEColFun_symm y.1 x.1)

private lemma smallTypeEColoring_get {n : ℕ} {x y : Fin n} (h : x ≠ y) :
    (smallTypeEColoring n).get x y h = typeEColFun x.1 y.1 :=
  rfl

private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun h ↦ hab (congrArg Fin.val h)

private lemma typeEColFun_vals :
    typeEColFun 0 4 = 0 ∧ typeEColFun 0 1 = 1 ∧ typeEColFun 0 2 = 2 ∧
    typeEColFun 0 3 = 3 ∧ typeEColFun 1 2 = 3 ∧ typeEColFun 1 3 = 2 ∧
    typeEColFun 2 3 = 1 := by
  decide

private lemma isExactEdgeLabeling_smallTypeEColoring {n : ℕ} (hn : 5 ≤ n) :
    IsExactEdgeLabeling (smallTypeEColoring n) := by
  rw [isExactEdgeLabeling_top_iff]
  intro c
  fin_cases c
  · exact ⟨⟨0, by omega⟩, ⟨4, by omega⟩, fin_mk_ne _ _ (by decide),
      by simpa [smallTypeEColoring_get] using typeEColFun_vals.1⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fin_mk_ne _ _ (by decide),
      by simpa [smallTypeEColoring_get] using typeEColFun_vals.2.1⟩
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fin_mk_ne _ _ (by decide),
      by simpa [smallTypeEColoring_get] using typeEColFun_vals.2.2.1⟩
  · exact ⟨⟨0, by omega⟩, ⟨3, by omega⟩, fin_mk_ne _ _ (by decide),
      by simpa [smallTypeEColoring_get] using typeEColFun_vals.2.2.2.1⟩

private lemma min_max_pair_fin {n : ℕ} {x y : Fin n} {u v : ℕ} (hu : u < n) (hv : v < n)
    (hmin : min x.1 y.1 = u) (hmax : max x.1 y.1 = v) :
    s(x, y) = s((⟨u, hu⟩ : Fin n), ⟨v, hv⟩) := by
  have hxy : (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u) := by omega
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl : x = ⟨u, hu⟩ := Fin.ext hx
    obtain rfl : y = ⟨v, hv⟩ := Fin.ext hy
    rfl
  · obtain rfl : x = ⟨v, hv⟩ := Fin.ext hx
    obtain rfl : y = ⟨u, hu⟩ := Fin.ext hy
    exact Sym2.eq_swap

private lemma typeEColFun_eq_cases (x y : ℕ) :
    (typeEColFun x y = 1 → (min x y = 0 ∧ max x y = 1) ∨ (min x y = 2 ∧ max x y = 3)) ∧
    (typeEColFun x y = 2 ↔ (min x y = 0 ∧ max x y = 2) ∨ (min x y = 1 ∧ max x y = 3)) ∧
    (typeEColFun x y = 3 ↔ (min x y = 0 ∧ max x y = 3) ∨ (min x y = 1 ∧ max x y = 2)) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  dsimp only [typeEColFun]
  split_ifs with c1 c2 c3
  · exact ⟨fun _ ↦ c1, ⟨fun h ↦ absurd h h12, fun _ ↦ by omega⟩,
      ⟨fun h ↦ absurd h h13, fun _ ↦ by omega⟩⟩
  · exact ⟨fun h ↦ absurd h h12.symm, ⟨fun _ ↦ c2, fun _ ↦ rfl⟩,
      ⟨fun h ↦ absurd h h23, fun _ ↦ by omega⟩⟩
  · exact ⟨fun h ↦ absurd h h13.symm, ⟨fun h ↦ absurd h h23.symm, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ c3, fun _ ↦ rfl⟩⟩
  · exact ⟨fun h ↦ absurd h h01, ⟨fun h ↦ absurd h h02, fun h ↦ absurd h c2⟩,
      ⟨fun h ↦ absurd h h03, fun h ↦ absurd h c3⟩⟩

private lemma typeEColFun_pair_iff {n : ℕ} (hn : 4 ≤ n) {x y : Fin n} :
    (typeEColFun x.1 y.1 = 1 →
      s(x, y) = s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∨
      s(x, y) = s((⟨2, by omega⟩ : Fin n), ⟨3, by omega⟩)) ∧
    (typeEColFun x.1 y.1 = 2 ↔
      s(x, y) = s((⟨0, by omega⟩ : Fin n), ⟨2, by omega⟩) ∨
      s(x, y) = s((⟨1, by omega⟩ : Fin n), ⟨3, by omega⟩)) ∧
    (typeEColFun x.1 y.1 = 3 ↔
      s(x, y) = s((⟨0, by omega⟩ : Fin n), ⟨3, by omega⟩) ∨
      s(x, y) = s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩)) := by
  have hcases := typeEColFun_eq_cases x.1 y.1
  have mk_pair : ∀ {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : u₁ < n) (hv₁ : v₁ < n) (hu₂ : u₂ < n) (hv₂ : v₂ < n),
      (min x.1 y.1 = u₁ ∧ max x.1 y.1 = v₁) ∨ (min x.1 y.1 = u₂ ∧ max x.1 y.1 = v₂) →
      s(x, y) = s((⟨u₁, hu₁⟩ : Fin n), ⟨v₁, hv₁⟩) ∨
      s(x, y) = s((⟨u₂, hu₂⟩ : Fin n), ⟨v₂, hv₂⟩) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h
    rcases h with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
    · exact Or.inl (min_max_pair_fin hu₁ hv₁ hm1 hm2)
    · exact Or.inr (min_max_pair_fin hu₂ hv₂ hm1 hm2)
  refine ⟨fun h ↦ mk_pair (by omega) (by omega) (by omega) (by omega) (hcases.1 h),
    ⟨fun h ↦ mk_pair (by omega) (by omega) (by omega) (by omega) (hcases.2.1.mp h), fun hs ↦ ?_⟩,
    ⟨fun h ↦ mk_pair (by omega) (by omega) (by omega) (by omega) (hcases.2.2.mp h), fun hs ↦ ?_⟩⟩
  · rcases hs with hs | hs <;> rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact typeEColFun_vals.2.2.1
    · rw [typeEColFun_symm]; exact typeEColFun_vals.2.2.1
    · exact typeEColFun_vals.2.2.2.2.2.1
    · rw [typeEColFun_symm]; exact typeEColFun_vals.2.2.2.2.2.1
  · rcases hs with hs | hs <;> rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact typeEColFun_vals.2.2.2.1
    · rw [typeEColFun_symm]; exact typeEColFun_vals.2.2.2.1
    · exact typeEColFun_vals.2.2.2.2.1
    · rw [typeEColFun_symm]; exact typeEColFun_vals.2.2.2.2.1

private lemma isP5TypeE_smallTypeEColoring {n : ℕ} (hn : 5 ≤ n) :
    IsP5TypeE (smallTypeEColoring n) := by
  rw [isP5TypeE_iff]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  have hnod : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, Fin.ext_iff, a, b, c, d]
    exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, id⟩
  refine ⟨a, b, c, d, 0, 1, 2, 3, hnod, by decide, fun _ ↦ typeEColFun_vals.2.1,
    fun x y _ hc ↦ (typeEColFun_pair_iff (by omega)).1 hc,
    fun x y _ ↦ (typeEColFun_pair_iff (by omega)).2.1,
    fun x y _ ↦ (typeEColFun_pair_iff (by omega)).2.2, fun x y h ↦ ?_⟩
  have h4 : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := fun z ↦ by fin_cases z <;> simp
  exact h4 ((smallTypeEColoring n).get x y h)

private lemma typeEColFun_ne_zero_of_lt_four {x y : ℕ} (hx : x < 4) (hy : y < 4) (hxy : x ≠ y) :
    typeEColFun x y ≠ 0 := by
  have h : min x y < max x y ∧ max x y < 4 := by omega
  dsimp only [typeEColFun]
  split_ifs <;> first | decide | omega

private lemma smallTypeEColoring_card_le_two {n : ℕ} (hn : 5 ≤ n) (i : Fin 4) (hi : i ≠ 0) :
    ((smallTypeEColoring n).labelGraph i).edgeFinset.card ≤ 2 := by
  classical
  have hsub_of : ∀ (u₁ v₁ u₂ v₂ : Fin n),
      (∀ x y : Fin n, x ≠ y → typeEColFun x.1 y.1 = i →
        s(x, y) = s(u₁, v₁) ∨ s(x, y) = s(u₂, v₂)) →
      ((smallTypeEColoring n).labelGraph i).edgeFinset.card ≤ 2 := by
    intro u₁ v₁ u₂ v₂ hmem
    have hsub : ((smallTypeEColoring n).labelGraph i).edgeFinset ⊆
        ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 (Fin n))) := by
      intro ed hed
      induction ed using Sym2.inductionOn with | hf x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hed
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem x y hed.1 hed.2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  fin_cases i
  · exact absurd rfl hi
  · exact hsub_of ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      fun x y _ hc ↦ (typeEColFun_pair_iff (by omega)).1 hc
  · exact hsub_of ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
      fun x y _ hc ↦ (typeEColFun_pair_iff (by omega)).2.1.mp hc
  · exact hsub_of ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      fun x y _ hc ↦ (typeEColFun_pair_iff (by omega)).2.2.mp hc

private lemma not_hasMonochromaticFamilyCopy_smallTypeEColoring {n ℓ : ℕ}
    (hn5 : 5 ≤ n) (hℓ2 : 2 ≤ ℓ) (hn_ub : n ≤ ℓ + 3) :
    ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) (smallTypeEColoring n) := by
  classical
  rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
  rintro ⟨i, S, hS⟩
  by_cases hi0 : i = 0
  · subst hi0
    let G_S := ((smallTypeEColoring n).labelGraph 0).induce (S : Set (Fin n))
    let f : Fin 4 → Fin n := fun j ↦ ⟨j.1, by omega⟩
    let small : Finset (Fin n) := Finset.image f Finset.univ
    let big : Finset (Fin n) := Finset.univ \ small
    have hsmall_card : small.card = 4 := by
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      dsimp only [small]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hbig_card : big.card = n - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hsmall_card]
    have hmem_small : ∀ v : Fin n, v ∈ small ↔ v.1 < 4 := fun v ↦ by
      simp only [small, Finset.mem_image, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
    have hS_sub_big : S ⊆ big := by
      intro v hvS
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ v, fun hv_small ↦ ?_⟩
      have hdeg := le_degree_of_isVertexConnected (G := G_S) hS ⟨v, hvS⟩
      have himg : (G_S.neighborFinset ⟨v, hvS⟩).image Subtype.val ⊆ big := by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨⟨w', hw'S⟩, hw'N, rfl⟩ := hw
        have hadj := (G_S.mem_neighborFinset ⟨v, hvS⟩ ⟨w', hw'S⟩).mp hw'N
        rw [SimpleGraph.induce_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ w', fun hw'_small ↦ typeEColFun_ne_zero_of_lt_four
          ((hmem_small v).mp hv_small) ((hmem_small w').mp hw'_small)
          (fun hval ↦ hadj.1 (Fin.ext hval)) hadj.2⟩
      have hcard_nb : G_S.degree ⟨v, hvS⟩ ≤ big.card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ Subtype.val_injective]
        exact Finset.card_le_card himg
      omega
    have hScard_le : S.card ≤ n - 4 := (Finset.card_le_card hS_sub_big).trans_eq hbig_card
    have hS_ge : ℓ + 1 ≤ S.card := by
      have h1 := hS.add_one_le_natCard
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
    omega
  · let G_S := ((smallTypeEColoring n).labelGraph i).induce (S : Set (Fin n))
    have h3 : 3 ≤ G_S.edgeFinset.card :=
      three_le_card_edgeFinset_of_isVertexConnected_two hℓ2 hS
    have hle : G_S.edgeFinset.card ≤ ((smallTypeEColoring n).labelGraph i).edgeFinset.card := by
      rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
      exact Fintype.card_le_of_injective _ (SimpleGraph.Copy.induce
        ((smallTypeEColoring n).labelGraph i) (S : Set (Fin n))).mapEdgeSet.injective
    have h2 := smallTypeEColoring_card_le_two hn5 i hi0
    omega

private def gamma2ColFun (x y : Fin 5) : Fin 5 :=
  let a := min x.1 y.1; let b := max x.1 y.1
  if a = 0 then ⟨b - 1, by omega⟩ else 4

private lemma gamma2ColFun_symm (x y : Fin 5) : gamma2ColFun x y = gamma2ColFun y x := by
  simp only [gamma2ColFun, min_comm x.1 y.1, max_comm x.1 y.1]

private def gamma2Coloring : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 5) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ gamma2ColFun x y) (fun x y _ ↦ gamma2ColFun_symm y x)

private lemma gamma2Coloring_get {x y : Fin 5} (h : x ≠ y) :
    gamma2Coloring.get x y h = gamma2ColFun x y := rfl

private lemma exists_fin5_five_four_avoiding :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 5),
      IsExactEdgeLabeling C ∧
      ¬ HasRainbowCopy (SimpleGraph.pathGraph 5) C ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily 4) C := by
  classical
  refine ⟨gamma2Coloring, ?_, ?_, ?_⟩
  · rw [isExactEdgeLabeling_top_iff]
    intro c; fin_cases c <;> first
      | exact ⟨0, 1, by decide, by rw [gamma2Coloring_get]; decide⟩
      | exact ⟨0, 2, by decide, by rw [gamma2Coloring_get]; decide⟩
      | exact ⟨0, 3, by decide, by rw [gamma2Coloring_get]; decide⟩
      | exact ⟨0, 4, by decide, by rw [gamma2Coloring_get]; decide⟩
      | exact ⟨1, 2, by decide, by rw [gamma2Coloring_get]; decide⟩
  · refine not_hasRainbowCopy_pathGraph_five_of_isNearlyMonochromatic ?_
    rw [isNearlyMonochromatic_iff]
    refine ⟨0, 4, fun {x y} _ hx hy ↦ ?_⟩
    have hx0 : 0 < x.1 := Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h))
    have hy0 : 0 < y.1 := Nat.pos_of_ne_zero (fun h ↦ hy (Fin.ext h))
    have hmin : min x.1 y.1 ≠ 0 := by omega
    rw [gamma2Coloring_get]; simp [gamma2ColFun, hmin]
  · rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce]
    rintro ⟨i, S, hS⟩
    have hS5 : 5 ≤ S.card := by
      have h1 := hS.add_one_le_natCard
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by
      have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle ⊢; omega)
    have h0S : (0 : Fin 5) ∈ S := hS_univ ▸ Finset.mem_univ 0
    let G_S := (gamma2Coloring.labelGraph i).induce (S : Set (Fin 5))
    have hdeg := le_degree_of_isVertexConnected (G := G_S) hS ⟨0, h0S⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    by_cases hi4 : i = 4
    · subst hi4
      have hemp : G_S.neighborFinset ⟨0, h0S⟩ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨w, hwS⟩ hwN
        have hadj := (G_S.mem_neighborFinset ⟨0, h0S⟩ ⟨w, hwS⟩).mp hwN
        rw [SimpleGraph.induce_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
        have hcol : (gamma2ColFun 0 w).1 = 4 := congrArg Fin.val hadj.2
        dsimp only [gamma2ColFun] at hcol
        simp only [Fin.val_zero, Nat.zero_min, ↓reduceIte, Nat.zero_max] at hcol
        omega
      rw [hemp, Finset.card_empty] at hdeg; omega
    · have hle1 : (G_S.neighborFinset ⟨0, h0S⟩).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun ⟨a, haS⟩ ha ⟨b, hbS⟩ hb ↦ ?_
        have hadj_a := (G_S.mem_neighborFinset ⟨0, h0S⟩ ⟨a, haS⟩).mp ha
        have hadj_b := (G_S.mem_neighborFinset ⟨0, h0S⟩ ⟨b, hbS⟩).mp hb
        rw [SimpleGraph.induce_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj_a hadj_b
        have ha0 : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ hadj_a.1 (Fin.ext h.symm))
        have hb0 : 0 < b.1 := Nat.pos_of_ne_zero (fun h ↦ hadj_b.1 (Fin.ext h.symm))
        have hva : a.1 - 1 = i.1 := by
          simpa [gamma2Coloring_get, gamma2ColFun] using congrArg Fin.val hadj_a.2
        have hvb : b.1 - 1 = i.1 := by
          simpa [gamma2Coloring_get, gamma2ColFun] using congrArg Fin.val hadj_b.2
        exact Subtype.ext (Fin.ext (by dsimp only; omega))
      omega

private lemma gallaiRamseyConnectivity_four_eq_add_four {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ4 : ℓ ≤ 4) :
    gallaiRamseyConnectivity 4 (SimpleGraph.pathGraph 5) ℓ = ℓ + 4 := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm
  · refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_eq_four_of_le (by decide) (by decide)]; omega))
      fun C hC ↦ ?_
    by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
    · exact Or.inl hrain
    · right
      rcases rainbow_pathGraph_five_exact_four_of_six_le
        (by rw [Fintype.card_fin]; omega) C hC hrain with ⟨d, _, hpart⟩ | hnm | hD | hE
      · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition (by decide) (by omega) hC hpart
      · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic
          (by rw [Fintype.card_fin]; omega) hnm
      · exact hasMonochromaticFamilyCopy_of_isP5TypeD (by rw [Fintype.card_fin]; omega) hD
      · exact hasMonochromaticFamilyCopy_of_isP5TypeE (by rw [Fintype.card_fin]) hE
  · rw [le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily ℓ)]
    intro n _ hnb hlt
    rw [basicLowerBound_eq_four_of_le (by decide) (by decide)] at hnb
    by_cases hn4 : n = 4
    · subst hn4; exact exists_k4_avoiding (by decide) (by decide) hℓ2
    · have hn5 : 5 ≤ n := by omega
      exact ⟨smallTypeEColoring n, isExactEdgeLabeling_smallTypeEColoring hn5,
        not_hasRainbowCopy_pathGraph_five_of_isP5TypeE (isP5TypeE_smallTypeEColoring hn5),
        not_hasMonochromaticFamilyCopy_smallTypeEColoring hn5 hℓ2 (by omega)⟩

private lemma gallaiRamseyConnectivity_six_eq_five {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    gallaiRamseyConnectivity 6 (SimpleGraph.pathGraph 5) ℓ = 5 := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm
  · refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_eq_four_of_le (by decide) (by decide)]; decide))
      fun C hC ↦ Or.inl (hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five C hC)
  · rw [le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily ℓ)]
    intro n _ hnb hlt
    rw [basicLowerBound_eq_four_of_le (by decide) (by decide)] at hnb
    have hn4 : n = 4 := by omega
    subst hn4; exact exists_k4_avoiding (by decide) (by decide) hℓ2

private lemma gallaiRamseyConnectivity_five_eq_five_of_le_three {ℓ : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) :
    gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) ℓ = 5 := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm
  · refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_eq_four_of_le (by decide) (by decide)]; decide))
      fun C hC ↦ ?_
    by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
    · exact Or.inl hrain
    · right
      rcases rainbow_pathGraph_five_exact_five_le (by decide) (by rw [Fintype.card_fin])
        C hC hrain with ⟨d, _, hpart⟩ | hnm
      · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition (by decide) (by omega) hC hpart
      · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic
          (by rw [Fintype.card_fin]; omega) hnm
  · rw [le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily ℓ)]
    intro n _ hnb hlt
    rw [basicLowerBound_eq_four_of_le (by decide) (by decide)] at hnb
    have hn4 : n = 4 := by omega
    subst hn4; exact exists_k4_avoiding (by decide) (by decide) hℓ2

private lemma gallaiRamseyConnectivity_seven_le_eq_basicLowerBound {k ℓ : ℕ}
    (hk : 7 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓ5 : ℓ ≤ 5) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = basicLowerBound k := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm _ (basicLowerBound_le_gallaiRamseyNumber (SimpleGraph.pathGraph 5)
    (by omega) (exists_vertexConnectedFamily ℓ))
  have hb5 : 5 ≤ basicLowerBound k := five_le_basicLowerBound_of_seven_le hk
  refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by omega)
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr le_rfl) fun C hC ↦ ?_
  by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
  · exact Or.inl hrain
  · right
    rcases rainbow_pathGraph_five_exact_five_le (by omega) (by rw [Fintype.card_fin]; exact hb5)
      C hC hrain with ⟨d, _, hpart⟩ | hnm
    · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition (by omega) (by omega) hC hpart
    · have hk_le := le_of_isNearlyMonochromatic_of_isExactEdgeLabeling hC hnm
      exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic
        (by rw [Fintype.card_fin]; omega) hnm

end SmallHelpers

/-! ### 2. `2`-Connected Graphs (`ℓ = 2`) -/

section TwoConnected

/-- Every `3`-edge-coloring of `K_n` with `n ≥ 7` contains a rainbow `P_5` or a monochromatic
`2`-vertex-connected subgraph. -/
theorem forall_rainbow_or_vertexConnected_three_two {n : ℕ} (hn : 7 ≤ n)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3)) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C ∨
      HasMonochromaticFamilyCopy (vertexConnectedFamily 2) C := by
  classical
  right
  have hex : ∃ c : Fin 3, n ≤ (C.labelGraph c).edgeFinset.card := by
    by_contra! hlt
    have hle : ∀ c : Fin 3, (C.labelGraph c).edgeFinset.card ≤ n - 1 := fun c ↦
      Nat.le_pred_of_lt (hlt c)
    have hsum_le : ∑ c : Fin 3, (C.labelGraph c).edgeFinset.card ≤ 3 * (n - 1) := by
      calc ∑ c : Fin 3, (C.labelGraph c).edgeFinset.card
          ≤ ∑ _c : Fin 3, (n - 1) := Finset.sum_le_sum fun c _ ↦ hle c
        _ = 3 * (n - 1) := by simp
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        fun c ↦ (C.labelGraph c).edgeFinset := fun c₁ _ c₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.inductionOn with | hf x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj] at he1 he2
      exact hne (he1.2.symm.trans he2.2)
    have hunion : (Finset.univ : Finset (Fin 3)).biUnion (fun c ↦ (C.labelGraph c).edgeFinset) =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with | hf x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj, true_and,
        SimpleGraph.top_adj]
      exact ⟨fun ⟨_, hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨C.get x y hxy, hxy, rfl⟩⟩
    have hcard_eq : n.choose 2 = ∑ c : Fin 3, (C.labelGraph c).edgeFinset.card := by
      rw [← Finset.card_biUnion hdisj, hunion, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
    have h2ch := two_mul_choose_two_small n
    have hmul : 7 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
    omega
  obtain ⟨c, hc⟩ := hex
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnc : Nat.card (Fin n) ≤ (C.labelGraph c).edgeSet.ncard := by
    rw [Nat.card_fin, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact hc
  obtain ⟨v, w, hw⟩ := SimpleGraph.exists_isCycle_of_card_le hnc
  exact hasMonochromaticFamilyCopy_vertexConnectedFamily_iff.mpr
    ⟨c, w.toSubgraph, hw.isVertexConnected_two_toSubgraph⟩

/-- Exact value `gr_3(P_5 : ℱ^2) = 7`. -/
theorem gallaiRamseyConnectivity_three_pathGraph_five_two :
    gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) 2 = 7 := by
  apply le_antisymm
  · rw [gallaiRamseyConnectivity_def]
    refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_three_eq]; decide))
      fun C _ ↦ forall_rainbow_or_vertexConnected_three_two (by decide) C
  · rw [gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four
      (by decide) (by decide) (by decide)]
    have hb := (connectivityRamseyNumber_bounds (k := 3) (ℓ := 2) (by decide) (by decide)).1
    omega

/-- Exact value `gr_4(P_5 : ℱ^2) = 6`. -/
theorem gallaiRamseyConnectivity_four_pathGraph_five_two :
    gallaiRamseyConnectivity 4 (SimpleGraph.pathGraph 5) 2 = 6 :=
  gallaiRamseyConnectivity_four_eq_add_four (by decide) (by decide)

/-- Exact value `gr_5(P_5 : ℱ^2) = 5`. -/
theorem gallaiRamseyConnectivity_five_pathGraph_five_two :
    gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) 2 = 5 :=
  gallaiRamseyConnectivity_five_eq_five_of_le_three (by decide) (by decide)

/-- Exact value `gr_6(P_5 : ℱ^2) = 5`. -/
theorem gallaiRamseyConnectivity_six_pathGraph_five_two :
    gallaiRamseyConnectivity 6 (SimpleGraph.pathGraph 5) 2 = 5 :=
  gallaiRamseyConnectivity_six_eq_five (by decide)

/-- Exact value `gr_k(P_5 : ℱ^2) = ⌈(1 + √(1 + 8k)) / 2⌉` for all `k ≥ 7`. -/
theorem gallaiRamseyConnectivity_seven_le_pathGraph_five_two {k : ℕ} (hk : 7 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 2 = basicLowerBound k :=
  gallaiRamseyConnectivity_seven_le_eq_basicLowerBound hk (by decide) (by decide)

/-- Bundled exact piecewise formula for `gr_k(P_5 : ℱ^2)` for all `k ≥ 3`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_two_eq {k : ℕ} (hk : 3 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 2 =
      if k = 3 then 7
      else if k = 4 then 6
      else if k ≤ 6 then 5
      else basicLowerBound k := by
  split_ifs with h3 h4 h6
  · subst h3; exact gallaiRamseyConnectivity_three_pathGraph_five_two
  · subst h4; exact gallaiRamseyConnectivity_four_pathGraph_five_two
  · rcases (by omega : k = 5 ∨ k = 6) with rfl | rfl
    · exact gallaiRamseyConnectivity_five_pathGraph_five_two
    · exact gallaiRamseyConnectivity_six_pathGraph_five_two
  · exact gallaiRamseyConnectivity_seven_le_pathGraph_five_two (by omega)

end TwoConnected

/-! ### 3. `3`-Connected Graphs (`ℓ = 3`) -/

section ThreeConnected

/-- Bounds `13 ≤ gr_3(P_5 : ℱ^3) ≤ 20` from `gr_3(P_5 : ℱ^3) = R_3(ℱ^3)`. -/
theorem gallaiRamseyConnectivity_three_pathGraph_five_three_bounds :
    13 ≤ gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) 3 ∧
      gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) 3 ≤ 20 := by
  rw [gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four
    (by decide) (by decide) (by decide)]
  obtain ⟨hlo, hhi⟩ := connectivityRamseyNumber_bounds (k := 3) (ℓ := 3) (by decide) (by decide)
  have hlt : (connectivityRamseyNumber 3 3 : ℝ) < (21 : ℕ) := by push_cast at hhi ⊢; linarith
  have hnat : connectivityRamseyNumber 3 3 < 21 := by exact_mod_cast hlt
  omega

/-- Exact value `gr_4(P_5 : ℱ^3) = 7`. -/
theorem gallaiRamseyConnectivity_four_pathGraph_five_three :
    gallaiRamseyConnectivity 4 (SimpleGraph.pathGraph 5) 3 = 7 :=
  gallaiRamseyConnectivity_four_eq_add_four (by decide) (by decide)

/-- Exact value `gr_5(P_5 : ℱ^3) = 5`. -/
theorem gallaiRamseyConnectivity_five_pathGraph_five_three :
    gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) 3 = 5 :=
  gallaiRamseyConnectivity_five_eq_five_of_le_three (by decide) (by decide)

/-- Exact value `gr_6(P_5 : ℱ^3) = 5`. -/
theorem gallaiRamseyConnectivity_six_pathGraph_five_three :
    gallaiRamseyConnectivity 6 (SimpleGraph.pathGraph 5) 3 = 5 :=
  gallaiRamseyConnectivity_six_eq_five (by decide)

/-- Exact value `gr_k(P_5 : ℱ^3) = ⌈(1 + √(1 + 8k)) / 2⌉` for all `k ≥ 7`. -/
theorem gallaiRamseyConnectivity_seven_le_pathGraph_five_three {k : ℕ} (hk : 7 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 3 = basicLowerBound k :=
  gallaiRamseyConnectivity_seven_le_eq_basicLowerBound hk (by decide) (by decide)

/-- Bundled exact piecewise formula for `gr_k(P_5 : ℱ^3)` for all `k ≥ 4`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_three_eq {k : ℕ} (hk : 4 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 3 =
      if k = 4 then 7
      else if k ≤ 6 then 5
      else basicLowerBound k := by
  split_ifs with h4 h6
  · subst h4; exact gallaiRamseyConnectivity_four_pathGraph_five_three
  · rcases (by omega : k = 5 ∨ k = 6) with rfl | rfl
    · exact gallaiRamseyConnectivity_five_pathGraph_five_three
    · exact gallaiRamseyConnectivity_six_pathGraph_five_three
  · exact gallaiRamseyConnectivity_seven_le_pathGraph_five_three (by omega)

end ThreeConnected

/-! ### 4. `4`-Connected Graphs (`ℓ = 4`) -/

section FourConnected

/-- Bounds `19 ≤ gr_3(P_5 : ℱ^4) ≤ 30` from `gr_3(P_5 : ℱ^4) = R_3(ℱ^4)`. -/
theorem gallaiRamseyConnectivity_three_pathGraph_five_four_bounds :
    19 ≤ gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) 4 ∧
      gallaiRamseyConnectivity 3 (SimpleGraph.pathGraph 5) 4 ≤ 30 := by
  rw [gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four
    (by decide) (by decide) (by decide)]
  obtain ⟨hlo, hhi⟩ := connectivityRamseyNumber_bounds (k := 3) (ℓ := 4) (by decide) (by decide)
  have hlt : (connectivityRamseyNumber 3 4 : ℝ) < (31 : ℕ) := by push_cast at hhi ⊢; linarith
  have hnat : connectivityRamseyNumber 3 4 < 31 := by exact_mod_cast hlt
  omega

/-- Exact value `gr_4(P_5 : ℱ^4) = 8`. -/
theorem gallaiRamseyConnectivity_four_pathGraph_five_four :
    gallaiRamseyConnectivity 4 (SimpleGraph.pathGraph 5) 4 = 8 :=
  gallaiRamseyConnectivity_four_eq_add_four (by decide) (by decide)

/-- Exact value `gr_5(P_5 : ℱ^4) = 6`. -/
theorem gallaiRamseyConnectivity_five_pathGraph_five_four :
    gallaiRamseyConnectivity 5 (SimpleGraph.pathGraph 5) 4 = 6 := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm
  · refine gallaiRamseyNumber_le_of_mem (SimpleGraph.pathGraph 5) (by decide)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr
        (by rw [basicLowerBound_eq_four_of_le (by decide) (by decide)]; decide))
      fun C hC ↦ ?_
    by_cases hrain : HasRainbowCopy (SimpleGraph.pathGraph 5) C
    · exact Or.inl hrain
    · right
      rcases rainbow_pathGraph_five_exact_five_le (by decide) (by rw [Fintype.card_fin]; decide)
        C hC hrain with ⟨d, _, hpart⟩ | hnm
      · exact hasMonochromaticFamilyCopy_of_isDominantColorPartition
          (by decide) (by decide) hC hpart
      · exact hasMonochromaticFamilyCopy_of_isNearlyMonochromatic (by rw [Fintype.card_fin]) hnm
  · rw [le_gallaiRamseyNumber_iff (SimpleGraph.pathGraph 5) (by decide)
      (exists_vertexConnectedFamily 4)]
    intro n _ hnb hlt
    rw [basicLowerBound_eq_four_of_le (by decide) (by decide)] at hnb
    by_cases hn4 : n = 4
    · subst hn4; exact exists_k4_avoiding (by decide) (by decide) (by decide)
    · have hn5 : n = 5 := by omega
      subst hn5; exact exists_fin5_five_four_avoiding

/-- Exact value `gr_6(P_5 : ℱ^4) = 5`. -/
theorem gallaiRamseyConnectivity_six_pathGraph_five_four :
    gallaiRamseyConnectivity 6 (SimpleGraph.pathGraph 5) 4 = 5 :=
  gallaiRamseyConnectivity_six_eq_five (by decide)

/-- Exact value `gr_k(P_5 : ℱ^4) = ⌈(1 + √(1 + 8k)) / 2⌉` for all `k ≥ 7`. -/
theorem gallaiRamseyConnectivity_seven_le_pathGraph_five_four {k : ℕ} (hk : 7 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 4 = basicLowerBound k :=
  gallaiRamseyConnectivity_seven_le_eq_basicLowerBound hk (by decide) (by decide)

/-- Bundled exact piecewise formula for `gr_k(P_5 : ℱ^4)` for all `k ≥ 4`. -/
theorem gallaiRamseyConnectivity_pathGraph_five_four_eq {k : ℕ} (hk : 4 ≤ k) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) 4 =
      if k = 4 then 8
      else if k = 5 then 6
      else if k = 6 then 5
      else basicLowerBound k := by
  split_ifs with h4 h5 h6
  · subst h4; exact gallaiRamseyConnectivity_four_pathGraph_five_four
  · subst h5; exact gallaiRamseyConnectivity_five_pathGraph_five_four
  · subst h6; exact gallaiRamseyConnectivity_six_pathGraph_five_four
  · exact gallaiRamseyConnectivity_seven_le_pathGraph_five_four (by omega)

end FourConnected

end Papers.arxiv_2601_13944
