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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Papers.arxiv_2601_13944.MatulaConnectivity

/-!
# Gallai–Ramsey Numbers for Rainbow $K_{1,3}$ and $\ell$-Connected Graphs

Formalization of Section 3 (`\label{Sec3}`, Theorem `\label{K13}`) of
*Gallai-Ramsey Numbers for $\ell$-Connected Graphs*, using standard Lean axioms.

## Main declarations

- Ceiling and `basicLowerBound` helpers: `le_two_mul_sub_two_of_ceil_half_add_two_le`,
  `nat_ceil_half_add_two_le_iff`, `nat_ceil_half_add_one_iff`,
  `two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one`, and `basicLowerBound_lt_two_mul_sub_one`.
- Reusable $K_{2\ell-1}$ dominant-color lower-bound construction:
  `exists_dominantColor_avoiding_vertexConnectedFamily_of_le` and
  `exists_dominantColor_avoiding_vertexConnectedFamily`.
- Case 1 (`k = 3`, `ℓ ≥ 3`): `le_gallaiRamseyConnectivity_three_clawGraph` and
  `gallaiRamseyConnectivity_three_clawGraph_le`.
- General `k ≥ 4` exactness, Case 2 upper & monotone bounds, Case 3, and bundled
  Theorem `\label{K13}`: `gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound`,
  `forall_rainbow_or_vertexConnected_of_case2`, `gallaiRamseyConnectivity_clawGraph_case2_le`,
  `two_mul_le_of_forall_ge_rainbow_or_vertexConnected`,
  `forall_rainbow_or_vertexConnected_of_case3`, `gallaiRamseyConnectivity_clawGraph_case3_eq`, and
  `gallaiRamseyConnectivity_clawGraph_bounds`.
- Disproof of the literal Case 2 lower bound and concrete benchmarks / non-monotonicity:
  `gallaiRamseyConnectivity_clawGraph_lt_two_mul_of_case2`, `exists_case2_hypothesis_witness`,
  `not_theorem_K13_case2_lower_literal`, `gallaiRamseyConnectivity_clawGraph_four_three`,
  `gallaiRamseyConnectivity_clawGraph_four_four`,
  `gallaiRamseyConnectivity_clawGraph_four_five`,
  `gallaiRamseyConnectivity_clawGraph_five_five`,
  `gallaiRamseyConnectivity_clawGraph_four_three_lt`,
  `gallaiRamseyConnectivity_clawGraph_four_five_lt`, and
  `monotoneThreshold_clawGraph_five_five_lt_four_five`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`
(`arXiv:2601.13944v1`):
- Section 3, Theorem `\label{K13}` (lines 313–334):
  - Case 1 (`k = 3`, `ℓ ≥ 3`): `le_gallaiRamseyConnectivity_three_clawGraph` and
    `gallaiRamseyConnectivity_three_clawGraph_le`.
  - Case 2 (`4 ≤ k ≤ ⌈ℓ/2⌉ + 1`, `ℓ ≥ 3`): `exists_dominantColor_avoiding_vertexConnectedFamily`,
    `forall_rainbow_or_vertexConnected_of_case2`, `gallaiRamseyConnectivity_clawGraph_case2_le`,
    `two_mul_le_of_forall_ge_rainbow_or_vertexConnected`, and
    `not_theorem_K13_case2_lower_literal`.
  - Case 3 (`k ≥ ⌈ℓ/2⌉ + 2`, `ℓ ≥ 3`): `forall_rainbow_or_vertexConnected_of_case3`,
    `gallaiRamseyConnectivity_clawGraph_case3_eq`, and
    `gallaiRamseyConnectivity_clawGraph_bounds`.

## Formalization Notes

In Section 3 (`\label{K13}`, lines 314–315 and proof line 325), Case 2 states that
`2ℓ ≤ gr_k(K_{1,3} : ℱ^ℓ)` whenever `ℓ ≥ 3` and `4 ≤ k ≤ ⌈ℓ/2⌉ + 1`, deducing this from the
`K_{2ℓ-1}` dominant-color coloring avoiding rainbow `K_{1,3}` and monochromatic `ℓ`-connected
subgraphs. However, `gr_k(G : ℋ)` is defined on line 108 as the *minimum* integer `n` such that
every exact `k`-edge-coloring of `K_n` contains either a rainbow `G` or a monochromatic `H ∈ ℋ`.
For every `k ≥ 4`, `basicLowerBound k < 2 * (k - 1)`, so every exact `k`-edge-coloring of
`K_{basicLowerBound k}` already contains a rainbow `K_{1,3}`
(`hasRainbowCopy_clawGraph_of_lt_two_mul_sub_one`), yielding
`gallaiRamseyConnectivity k clawGraph ℓ = basicLowerBound k < 2 * ℓ` for all `ℓ ≥ 3` and
`4 ≤ k ≤ ⌈ℓ/2⌉ + 1` (e.g., `gallaiRamseyConnectivity 4 clawGraph 5 = 4 < 10`; see
`not_theorem_K13_case2_lower_literal`). The `K_{2ℓ-1}` construction instead proves `2 * ℓ ≤ n₀`
for the *monotone* threshold `n₀` valid for all `n ≥ n₀`
(`two_mul_le_of_forall_ge_rainbow_or_vertexConnected`).
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Arithmetic and Ceiling Helpers -/

section ArithmeticHelpers

/-- Converting `⌈ℓ / 2⌉₊ + 2 ≤ k` into `ℓ ≤ 2 * (k - 2)`. -/
theorem le_two_mul_sub_two_of_ceil_half_add_two_le {k ℓ : ℕ}
    (hk : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) : ℓ ≤ 2 * (k - 2) := by
  have hk2 : 2 ≤ k := by omega
  have hceil : Nat.ceil ((ℓ : ℝ) / 2) ≤ k - 2 := by omega
  have hreal : (ℓ : ℝ) / 2 ≤ ((k - 2 : ℕ) : ℝ) := Nat.ceil_le.mp hceil
  have hreal2 : (ℓ : ℝ) ≤ ((2 * (k - 2) : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hreal2

/-- Equivalence between `⌈ℓ / 2⌉₊ + 2 ≤ k` and `ℓ ≤ 2 * (k - 2)` for `1 ≤ ℓ`. -/
theorem nat_ceil_half_add_two_le_iff {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k ↔ ℓ ≤ 2 * (k - 2) := by
  refine ⟨le_two_mul_sub_two_of_ceil_half_add_two_le, fun h ↦ ?_⟩
  have hk3 : 3 ≤ k := by omega
  have hreal : (ℓ : ℝ) / 2 ≤ ((k - 2 : ℕ) : ℝ) := by
    have hnat : (ℓ : ℝ) ≤ ((2 * (k - 2) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hnat ⊢
    linarith
  have hceil : Nat.ceil ((ℓ : ℝ) / 2) ≤ k - 2 := Nat.ceil_le.mpr hreal
  omega

/-- Equivalence between `k ≤ ⌈ℓ / 2⌉₊ + 1` and `2 * (k - 2) ≤ ℓ - 1` for `1 ≤ ℓ`. -/
theorem nat_ceil_half_add_one_iff {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 ↔ 2 * (k - 2) ≤ ℓ - 1 := by
  have hneg : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 ↔ ¬ (Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) := by omega
  rw [hneg, nat_ceil_half_add_two_le_iff hℓ]
  omega

/-- Converting `k ≤ ⌈ℓ / 2⌉₊ + 1` (`1 ≤ ℓ`) into `2 * (k - 2) ≤ ℓ - 1`. -/
theorem two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one {k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) : 2 * (k - 2) ≤ ℓ - 1 :=
  (nat_ceil_half_add_one_iff hℓ).mp hk

private lemma two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- For all `k ≥ 4`, `basicLowerBound k < 2 * (k - 1)`. -/
theorem basicLowerBound_lt_two_mul_sub_one {k : ℕ} (hk : 4 ≤ k) :
    basicLowerBound k < 2 * (k - 1) := by
  have hle : basicLowerBound k ≤ 2 * k - 3 := by
    rw [basicLowerBound_le_iff]
    refine ⟨by omega, ?_⟩
    have hch := two_mul_choose_two_eq (2 * k - 3)
    have hsub : 2 * k - 3 - 1 = 2 * (k - 2) := by omega
    rw [hsub] at hch
    have hmul : 2 * k ≤ (2 * k - 3) * (2 * (k - 2)) := by
      have h1 : 5 * (2 * (k - 2)) ≤ (2 * k - 3) * (2 * (k - 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  omega

private lemma basicLowerBound_three_eq : basicLowerBound 3 = 3 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]; exact ⟨by omega, by decide⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have hch := two_mul_choose_two_eq 2
    omega

private lemma basicLowerBound_four_eq : basicLowerBound 4 = 4 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]; exact ⟨by omega, by decide⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have hch := two_mul_choose_two_eq 3
    omega

private lemma basicLowerBound_five_eq : basicLowerBound 5 = 4 := by
  apply le_antisymm
  · rw [basicLowerBound_le_iff]; exact ⟨by omega, by decide⟩
  · by_contra! hlt
    have hle := (basicLowerBound_le_iff.mp (Nat.lt_succ_iff.mp hlt)).2
    have hch := two_mul_choose_two_eq 3
    omega

private lemma sqrt_eleven_thirds_gt_nineteen_tenths : (19 : ℝ) / 10 < Real.sqrt (11 / 3) := by
  have hsq : Real.sqrt (11 / 3) ^ 2 = 11 / 3 := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (11 / 3) := Real.sqrt_nonneg _
  nlinarith

end ArithmeticHelpers

/-! ### 2. Dominant-Color Lower-Bound Construction on `K_{2\ell-1}` -/

section DominantColorConstruction

private lemma card_finset_le_of_inj {α : Type*} {m : ℕ} {P : Finset α}
    (f : P → Fin m) (hf : Function.Injective f) : P.card ≤ m := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- Dominant-color coloring on `Fin n` (`2 * (k - 1) ≤ n ≤ 2 * ℓ - 1`, `4 ≤ k`,
`2 * (k - 2) ≤ ℓ - 1`): exact, dominant color `0` (hence rainbow-`K_{1,3}`-free and
rainbow-`P_5`-free), and free of monochromatic `ℓ`-vertex-connected subgraphs. -/
theorem exists_dominantColor_avoiding_vertexConnectedFamily_of_le {k ℓ n : ℕ} (hk : 4 ≤ k)
    (hbound : 2 * (k - 2) ≤ ℓ - 1) (hn_lo : 2 * (k - 1) ≤ n) (hn_hi : n ≤ 2 * ℓ - 1) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      IsExactEdgeLabeling C ∧
      IsDominantColor C ⟨0, by omega⟩ ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  have hℓ5 : 5 ≤ ℓ := by omega
  let p₁ : ℕ := min ℓ (n - 2 * (k - 2))
  have hp1_ge2 : 2 ≤ p₁ := by dsimp only [p₁]; omega
  have hp1_le : p₁ ≤ ℓ := min_le_left _ _
  have hrest_lo : 2 * (k - 2) ≤ n - p₁ := by dsimp only [p₁]; omega
  have hrest_hi : n - p₁ ≤ ℓ - 1 := by dsimp only [p₁]; omega
  have hp1_lt : p₁ < n := by omega
  let z0 : Fin k := ⟨0, by omega⟩
  let part : Fin n → Fin k := fun v ↦
    if v.1 < p₁ then ⟨1, by omega⟩
    else
      let t := v.1 - p₁
      if h : t / 2 < k - 3 then ⟨t / 2 + 2, by omega⟩
      else ⟨k - 1, by omega⟩
  let C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k) :=
    SimpleGraph.EdgeLabeling.mk
      (fun x y _ ↦ if part x = part y then part x else z0)
      (fun x y _ ↦ by
        by_cases h : part x = part y
        · simp [h]
        · have h' : part y ≠ part x := Ne.symm h
          simp [h, h'])
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [isExactEdgeLabeling_top_iff]
    intro c
    by_cases hc0 : c.1 = 0
    · let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨p₁, hp1_lt⟩
      have hpx : part x = ⟨1, by omega⟩ := by
        dsimp only [part, x]; simp [show (0 : ℕ) < p₁ by omega]
      have hpy_ge : 2 ≤ (part y).1 := by
        dsimp only [part, y]
        rw [ite_eq_right_iff.mpr (by intro h; omega)]
        split_ifs <;> (dsimp; omega)
      have hpne : part x ≠ part y := fun h ↦ by
        have := congrArg Fin.val h; rw [hpx] at this; dsimp at this; omega
      refine ⟨x, y, Fin.ne_of_val_ne (by dsimp only [x, y]; omega), ?_⟩
      simp only [C, SimpleGraph.EdgeLabeling.get_mk, hpne, ↓reduceIte]
      exact Fin.ext hc0.symm
    · by_cases hc1 : c.1 = 1
      · let x : Fin n := ⟨0, by omega⟩
        let y : Fin n := ⟨1, by omega⟩
        have hpx : part x = c := Fin.ext (by
          dsimp only [part, x]; simp [show (0 : ℕ) < p₁ by omega, hc1])
        have hpy : part y = c := Fin.ext (by
          dsimp only [part, y]; simp [show (1 : ℕ) < p₁ by omega, hc1])
        refine ⟨x, y, Fin.ne_of_val_ne (by dsimp only [x, y]; omega), ?_⟩
        simp only [C, SimpleGraph.EdgeLabeling.get_mk, hpx, hpy, ↓reduceIte]
      · have hpair : ∃ x y : Fin n, x ≠ y ∧ part x = c ∧ part y = c := by
          by_cases hc_mid : c.1 < k - 1
          · let j := c.1 - 2
            have hj_lt : j < k - 3 := by omega
            let x : Fin n := ⟨p₁ + 2 * j, by omega⟩
            let y : Fin n := ⟨p₁ + 2 * j + 1, by omega⟩
            refine ⟨x, y, Fin.ne_of_val_ne (by dsimp only [x, y]; omega), Fin.ext ?_, Fin.ext ?_⟩
            · dsimp only [part, x]
              rw [ite_eq_right_iff.mpr (by intro h; omega)]
              simp [hj_lt]; omega
            · dsimp only [part, y]
              rw [ite_eq_right_iff.mpr (by intro h; omega)]
              have hdiv : (p₁ + 2 * j + 1 - p₁) / 2 = j := by omega
              simp [hdiv, hj_lt]; omega
          · have hck : c.1 = k - 1 := by have := c.isLt; omega
            let j := k - 3
            let x : Fin n := ⟨p₁ + 2 * j, by omega⟩
            let y : Fin n := ⟨p₁ + 2 * j + 1, by omega⟩
            refine ⟨x, y, Fin.ne_of_val_ne (by dsimp only [x, y]; omega), Fin.ext ?_, Fin.ext ?_⟩
            · dsimp only [part, x]
              rw [ite_eq_right_iff.mpr (by intro h; omega)]
              simp [j]; omega
            · dsimp only [part, y]
              rw [ite_eq_right_iff.mpr (by intro h; omega)]
              have hdiv : (p₁ + 2 * j + 1 - p₁) / 2 = j := by omega
              simp [hdiv, j]; omega
        obtain ⟨x, y, hne, hpx, hpy⟩ := hpair
        refine ⟨x, y, hne, ?_⟩
        simp only [C, SimpleGraph.EdgeLabeling.get_mk, hpx, hpy, ↓reduceIte]
  · rw [isDominantColor_iff]
    intro v x y hvx hvy hx hy
    simp only [C, SimpleGraph.EdgeLabeling.get_mk] at hx hy ⊢
    split_ifs at hx hy ⊢ <;> first | rfl | exact absurd rfl hy | exact absurd rfl hx
  · rw [hasMonochromaticFamilyCopy_vertexConnectedFamily_iff]
    rintro ⟨i, H, hH⟩
    have : Fintype H.verts := Fintype.ofFinite H.verts
    have hcardH : ℓ + 1 ≤ Fintype.card H.verts := by
      have h1 := hH.add_one_le_natCard
      rw [Nat.card_eq_fintype_card] at h1
      exact h1
    by_cases hi0 : i = z0
    · subst hi0
      let S : Finset H.verts := Finset.univ.filter fun v ↦ p₁ ≤ v.1.1
      let φ : S → Fin (n - p₁) := fun v ↦ ⟨v.1.1.1 - p₁, by
        have hv := (Finset.mem_filter.mp v.2).2; omega⟩
      have hφ_inj : Function.Injective φ := fun u v huv ↦ by
        have hu := (Finset.mem_filter.mp u.2).2
        have hv := (Finset.mem_filter.mp v.2).2
        have heq := congrArg Fin.val huv; dsimp only [φ] at heq
        exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))
      have hScard : S.card ≤ n - p₁ := card_finset_le_of_inj φ hφ_inj
      have hS_lt : (S : Set H.verts).encard < (ℓ : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_lt.mpr (by omega)
      have hcompl : 1 < (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcompl
      obtain ⟨q⟩ := (SimpleGraph.isVertexConnected_iff.mp hH).2 hS_lt
        ⟨u, (Finset.mem_sdiff.mp hu).2⟩ ⟨v, (Finset.mem_sdiff.mp hv).2⟩
      cases q with
      | nil => exact huv rfl
      | @cons _ w _ hadj _ =>
        have hadjG : (C.labelGraph z0).Adj u.1 w.1.1 := H.adj_sub hadj
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadjG
        have hu_lt : u.1.1 < p₁ := by simpa [S] using (Finset.mem_sdiff.mp hu).2
        have hw_lt : w.1.1.1 < p₁ := by simpa [S] using w.2
        have hpu : part u.1 = ⟨1, by omega⟩ := by dsimp only [part]; simp [hu_lt]
        have hpw : part w.1.1 = ⟨1, by omega⟩ := by dsimp only [part]; simp [hw_lt]
        have hc_eq := hadjG.2
        simp only [C, SimpleGraph.EdgeLabeling.get_mk, hpu, hpw, ↓reduceIte] at hc_eq
        have := congrArg Fin.val hc_eq; dsimp [z0] at this; omega
    · let P : Finset (Fin n) := Finset.univ.filter fun x ↦ part x = i
      have hconn : H.coe.Connected :=
        (hH.anti (by exact_mod_cast (by omega : 1 ≤ ℓ))).connected one_ne_zero
      have hmemP : ∀ v : H.verts, v.1 ∈ P := fun v ↦ by
        have hnt : Nontrivial H.verts := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, huv⟩ := exists_ne v
        obtain ⟨q⟩ := hconn.preconnected v u
        cases q with
        | nil => exact absurd rfl huv
        | @cons _ w _ hadj _ =>
          have hadjG : (C.labelGraph i).Adj v.1 w.1 := H.adj_sub hadj
          rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadjG
          have hcol := hadjG.2
          simp only [C, SimpleGraph.EdgeLabeling.get_mk] at hcol
          split_ifs at hcol with hp
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩
          · exact absurd hcol.symm hi0
      let ψ : H.verts → P := fun v ↦ ⟨v.1, hmemP v⟩
      have hψ_inj : Function.Injective ψ := fun u v huv ↦ by
        have h1 : (ψ u).1 = (ψ v).1 := congrArg Subtype.val huv
        exact Subtype.ext h1
      have hP_ge : ℓ + 1 ≤ P.card := by
        have := Fintype.card_le_of_injective ψ hψ_inj
        rw [Fintype.card_coe] at this; omega
      have hP_le : P.card ≤ ℓ := by
        by_cases hi1 : i.1 = 1
        · have hlt : ∀ x ∈ P, x.1 < p₁ := fun x hx ↦ by
            have hpx := (Finset.mem_filter.mp hx).2
            by_contra! hge
            dsimp only [part] at hpx
            rw [ite_eq_right_iff.mpr (by intro h; omega)] at hpx
            split_ifs at hpx <;> have := congrArg Fin.val hpx <;> dsimp at this <;> omega
          let φ : P → Fin p₁ := fun x ↦ ⟨x.1.1, hlt x.1 x.2⟩
          have hφ_inj : Function.Injective φ := fun a b hab ↦ by
            have heq := congrArg Fin.val hab; dsimp only [φ] at heq
            exact Subtype.ext (Fin.ext heq)
          exact (card_finset_le_of_inj φ hφ_inj).trans hp1_le
        · by_cases hi_mid : i.1 < k - 1
          · have hi2 : 2 ≤ i.1 := by
              have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              omega
            have hband : ∀ x ∈ P, p₁ + 2 * (i.1 - 2) ≤ x.1 ∧ x.1 ≤ p₁ + 2 * (i.1 - 2) + 1 := by
              intro x hx
              have hpx := (Finset.mem_filter.mp hx).2
              dsimp only [part] at hpx
              split_ifs at hpx with h1 h2 <;>
                have := congrArg Fin.val hpx <;> dsimp at this <;> omega
            let φ : P → Fin 2 := fun x ↦
              ⟨x.1.1 - (p₁ + 2 * (i.1 - 2)), by have := hband x.1 x.2; omega⟩
            have hφ_inj : Function.Injective φ := fun a b hab ↦ by
              have ha := hband a.1 a.2; have hb := hband b.1 b.2
              have heq := congrArg Fin.val hab; dsimp only [φ] at heq
              exact Subtype.ext (Fin.ext (by omega))
            exact (card_finset_le_of_inj φ hφ_inj).trans (by omega)
          · have hge : ∀ x ∈ P, p₁ ≤ x.1 := fun x hx ↦ by
              have hpx := (Finset.mem_filter.mp hx).2
              by_contra! hlt
              dsimp only [part] at hpx; simp only [hlt, ↓reduceIte] at hpx
              have := congrArg Fin.val hpx; dsimp at this; omega
            let φ : P → Fin (n - p₁) := fun x ↦ ⟨x.1.1 - p₁, by have := hge x.1 x.2; omega⟩
            have hφ_inj : Function.Injective φ := fun a b hab ↦ by
              have ha := hge a.1 a.2; have hb := hge b.1 b.2
              have heq := congrArg Fin.val hab; dsimp only [φ] at heq
              exact Subtype.ext (Fin.ext (by omega))
            exact (card_finset_le_of_inj φ hφ_inj).trans (by omega)
      omega

/-- Reusable $K_{2\ell-1}$ dominant-color lower-bound construction (`4 ≤ k`,
`2 * (k - 2) ≤ ℓ - 1`, whence `5 ≤ ℓ` automatically). -/
theorem exists_dominantColor_avoiding_vertexConnectedFamily {k ℓ : ℕ} (hk : 4 ≤ k)
    (hbound : 2 * (k - 2) ≤ ℓ - 1) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin (2 * ℓ - 1)) (Fin k),
      IsExactEdgeLabeling C ∧
      IsDominantColor C ⟨0, by omega⟩ ∧
      ¬ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C :=
  exists_dominantColor_avoiding_vertexConnectedFamily_of_le hk hbound (by omega) le_rfl

end DominantColorConstruction

/-! ### 3. Case 1 of Theorem `\label{K13}` (`k = 3`, `ℓ ≥ 3`) -/

section CaseOne

private lemma top_get_symm {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {x y : V} (h : x ≠ y) : C.get x y h = C.get y x h.symm :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma not_isContained_labelGraph_of_isolated_pair {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3)}
    {C0 : SimpleGraph.TopEdgeLabeling (Fin (n - 2)) (Fin 2)}
    (hC0 : ∀ i : Fin 2, ∀ H : (C0.labelGraph i).Subgraph, ¬ H.coe.IsVertexConnected (ℓ - 1))
    (hrest : ∀ {x y : Fin n} (h : x ≠ y) (hx : 2 ≤ x.1) (hy : 2 ≤ y.1),
      C.get x y h = ⟨(C0.get ⟨x.1 - 2, by omega⟩ ⟨y.1 - 2, by omega⟩
        (fun hxy ↦ h (Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)))).1,
        by omega⟩)
    (c : Fin 2) (v_iso v_del : Fin n)
    (hiso : ∀ w : Fin n, ¬ (C.labelGraph ⟨c.1, by omega⟩).Adj v_iso w)
    (hne : v_del ≠ v_iso) (hge2 : ∀ x : Fin n, x ≠ v_iso → x ≠ v_del → 2 ≤ x.1)
    {r : ℕ} {K : SimpleGraph (Fin r)} (hK : K.IsVertexConnected ℓ)
    (hsub : K ⊑ C.labelGraph ⟨c.1, by omega⟩) : False := by
  let c3 : Fin 3 := ⟨c.1, by omega⟩
  have hsub1 := isContained_induce_compl_singleton_of_isolated (by omega : 1 ≤ ℓ) hK hsub hiso
  let v_del' : ↑({v_iso}ᶜ : Set (Fin n)) := ⟨v_del, hne⟩
  obtain ⟨T, hT⟩ := exists_subgraph_isVertexConnected_sub_one_induce_compl
    (by omega : 1 ≤ ℓ) hK hsub1 v_del'
  let V' := ↑({v_del'}ᶜ : Set ↑({v_iso}ᶜ : Set (Fin n)))
  have hV'_ge2 : ∀ x : V', 2 ≤ x.1.1.1 := fun x ↦
    hge2 x.1.1 x.1.2 fun h ↦ x.2 (Subtype.ext h)
  let φ : ((C.labelGraph c3).induce ({v_iso}ᶜ)).induce ({v_del'}ᶜ) ↪g C0.labelGraph c :=
    { toFun := fun x ↦ ⟨x.1.1.1 - 2, by have := hV'_ge2 x; omega⟩
      inj' := fun x y hxy ↦ by
        have hx := hV'_ge2 x; have hy := hV'_ge2 y
        have heq := congrArg Fin.val hxy; dsimp at heq
        exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))
      map_rel_iff' := fun {x y} ↦ by
        change (C0.labelGraph c).Adj _ _ ↔ (C.labelGraph c3).Adj x.1.1 y.1.1
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj,
          SimpleGraph.TopEdgeLabeling.labelGraph_adj]
        have hx := hV'_ge2 x; have hy := hV'_ge2 y
        constructor
        · rintro ⟨hxy, hcol⟩
          have hne_val : x.1.1.1 - 2 ≠ y.1.1.1 - 2 := Fin.val_ne_of_ne hxy
          have hxy' : x.1.1 ≠ y.1.1 := Fin.ne_of_val_ne (by omega)
          refine ⟨hxy', ?_⟩
          rw [hrest hxy' hx hy]
          have hval := congrArg Fin.val hcol
          exact Fin.ext hval
        · rintro ⟨hxy, hcol⟩
          have hne_val : x.1.1.1 ≠ y.1.1.1 := Fin.val_ne_of_ne hxy
          refine ⟨Fin.ne_of_val_ne (show x.1.1.1 - 2 ≠ y.1.1.1 - 2 by omega), ?_⟩
          rw [hrest hxy hx hy] at hcol
          have hval := congrArg Fin.val hcol
          exact Fin.ext hval }
  obtain ⟨K', ⟨eK'⟩⟩ := SimpleGraph.isContained_iff_exists_iso_subgraph.mp
    (T.coe_isContained.trans φ.isContained)
  exact hC0 c K' ((eK'.isVertexConnected_iff).mpr hT)

/-- Lower bound of Case 1 (`k = 3`, `3 ≤ ℓ`): `4 * (ℓ - 2) + 3 ≤ gr_3(K_{1,3} : ℱ^ℓ)`. -/
theorem le_gallaiRamseyConnectivity_three_clawGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    4 * (ℓ - 2) + 3 ≤ gallaiRamseyConnectivity 3 clawGraph ℓ := by
  rw [gallaiRamseyConnectivity_def,
    le_gallaiRamseyNumber_iff clawGraph (by decide) (exists_vertexConnectedFamily ℓ)]
  intro n _ hnb hlt
  have hn3 : 3 ≤ n := by
    have hch := (basicLowerBound_le_iff.mp hnb).2
    match n with
    | 0 | 1 | 2 => simp at hch
    | m + 3 => omega
  let m := n - 2
  have hm_le : m ≤ 2 * 2 * ((ℓ - 1) - 1) := by omega
  obtain ⟨C0, hC0⟩ := matula_exists_topEdgeLabeling_not_isVertexConnected_of_le (le_refl 2)
    (by omega : 2 ≤ ℓ - 1) hm_le
  let fC0 : Fin n → Fin n → Fin 3 := fun x y ↦
    if h : (⟨x.1 - 2, by omega⟩ : Fin m) = ⟨y.1 - 2, by omega⟩ then 0
    else ⟨(C0.get ⟨x.1 - 2, by omega⟩ ⟨y.1 - 2, by omega⟩ h).1, by omega⟩
  have hfC0_symm : ∀ x y : Fin n, fC0 x y = fC0 y x := fun x y ↦ by
    dsimp only [fC0]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · have hval := congrArg Fin.val (top_get_symm C0 h1)
      exact Fin.ext hval
  let C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3) :=
    SimpleGraph.EdgeLabeling.mk
      (fun x y _ ↦
        if (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0) then 2
        else if x.1 = 0 ∨ y.1 = 0 then 0
        else if x.1 = 1 ∨ y.1 = 1 then 1
        else fC0 x y)
      (fun x y _ ↦ by
        by_cases h01 : (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 1 ∧ y.1 = 0)
        · have h01' : (y.1 = 0 ∧ x.1 = 1) ∨ (y.1 = 1 ∧ x.1 = 0) := by tauto
          simp [h01, h01']
        · have h01' : ¬ ((y.1 = 0 ∧ x.1 = 1) ∨ (y.1 = 1 ∧ x.1 = 0)) := by tauto
          by_cases h0 : x.1 = 0 ∨ y.1 = 0
          · have h0' : y.1 = 0 ∨ x.1 = 0 := by tauto
            simp [h01, h01', h0, h0']
          · have h0' : ¬ (y.1 = 0 ∨ x.1 = 0) := by tauto
            by_cases h1 : x.1 = 1 ∨ y.1 = 1
            · have h1' : y.1 = 1 ∨ x.1 = 1 := by tauto
              simp [h01, h01', h0, h0', h1, h1']
            · have h1' : ¬ (y.1 = 1 ∨ x.1 = 1) := by tauto
              simp only [h01, h01', h0, h0', h1, h1', ↓reduceIte]
              exact hfC0_symm y x)
  have hC_get_02 : ∀ {x y : Fin n} (h : x ≠ y), x.1 = 0 → 2 ≤ y.1 → C.get x y h = 0 := by
    intro x y h hx hy; dsimp only [C]; rw [SimpleGraph.EdgeLabeling.get_mk]
    simp [hx, show y.1 ≠ 1 by omega]
  have hC_get_12 : ∀ {x y : Fin n} (h : x ≠ y), x.1 = 1 → 2 ≤ y.1 → C.get x y h = 1 := by
    intro x y h hx hy; dsimp only [C]; rw [SimpleGraph.EdgeLabeling.get_mk]
    simp [hx, show y.1 ≠ 0 by omega]
  have hC_get_01 : ∀ {x y : Fin n} (h : x ≠ y), x.1 = 0 → y.1 = 1 → C.get x y h = 2 := by
    intro x y h hx hy; dsimp only [C]; rw [SimpleGraph.EdgeLabeling.get_mk]; simp [hx, hy]
  have hC_get_rest : ∀ {x y : Fin n} (h : x ≠ y) (hx : 2 ≤ x.1) (hy : 2 ≤ y.1),
      C.get x y h = ⟨(C0.get ⟨x.1 - 2, by omega⟩ ⟨y.1 - 2, by omega⟩
        (fun hxy ↦ h (Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)))).1,
        by omega⟩ := by
    intro x y h hx hy; dsimp only [C]; rw [SimpleGraph.EdgeLabeling.get_mk]; dsimp only [fC0]
    split_ifs with h01 h0 h1 h2
    · omega
    · omega
    · omega
    · exact absurd (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)) h
    · rfl
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [isExactEdgeLabeling_top_iff]
    intro c
    fin_cases c
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega),
        hC_get_02 _ rfl le_rfl⟩
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega),
        hC_get_12 _ rfl le_rfl⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega),
        hC_get_01 _ rfl rfl⟩
  · apply not_hasRainbowCopy_clawGraph_of_isG1Coloring
    rw [isG1Coloring_iff]
    let P : Fin 3 → Set (Fin n) := fun j ↦
      if j = 0 then {v | v.1 = 0} else if j = 1 then {v | 2 ≤ v.1} else {v | v.1 = 1}
    refine ⟨Equiv.refl (Fin 3), P, ?_, ⟨0, 2, by decide,
      ⟨⟨0, by omega⟩, by simp [P]⟩, ⟨⟨1, by omega⟩, by simp [P]⟩⟩, ?_, ?_⟩
    · intro v
      by_cases hv0 : v.1 = 0
      · refine ⟨0, by simp [P, hv0], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [P] at hj <;> first | rfl | omega
      · by_cases hv1 : v.1 = 1
        · refine ⟨2, by simp [P, hv1], fun j hj ↦ ?_⟩
          fin_cases j <;> simp [P] at hj <;> first | rfl | omega
        · refine ⟨1, by simp [P]; omega, fun j hj ↦ ?_⟩
          fin_cases j <;> simp [P] at hj <;> first | rfl | omega
    · intro i x y hxy hx hy
      fin_cases i
      · change x.1 = 0 at hx; change 2 ≤ y.1 at hy
        exact hC_get_02 hxy hx hy
      · change 2 ≤ x.1 at hx; change y.1 = 1 at hy
        exact (top_get_symm C hxy).trans (hC_get_12 hxy.symm hy hx)
      · change x.1 = 1 at hx; change y.1 = 0 at hy
        exact (top_get_symm C hxy).trans (hC_get_01 hxy.symm hy hx)
    · intro i x y hxy hx hy
      fin_cases i
      · change 2 ≤ x.1 at hx; change 2 ≤ y.1 at hy
        rw [hC_get_rest hxy hx hy]
        let c0 := C0.get ⟨x.1 - 2, by omega⟩ ⟨y.1 - 2, by omega⟩
          (fun h ↦ hxy (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        have hlt2 : c0.1 < 2 := c0.isLt
        rcases (by omega : c0.1 = 0 ∨ c0.1 = 1) with hc | hc
        · left; exact Fin.ext hc
        · right; exact Fin.ext hc
      · change x.1 = 1 at hx; change y.1 = 1 at hy
        exact absurd (Fin.ext (by omega)) hxy
      · change x.1 = 0 at hx; change y.1 = 0 at hy
        exact absurd (Fin.ext (by omega)) hxy
  · rw [hasMonochromaticFamilyCopy_iff]
    rintro ⟨i, r, K, hK, hsub⟩
    rw [vertexConnectedFamily_iff] at hK
    fin_cases i
    · have hiso : ∀ w : Fin n, ¬ (C.labelGraph 0).Adj ⟨1, by omega⟩ w := fun w hw ↦ by
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hw
        have hw1 : w.1 ≠ 1 := Fin.val_ne_of_ne hw.1.symm
        by_cases h0 : w.1 = 0
        · have h2 := (top_get_symm C hw.1).trans (hC_get_01 hw.1.symm h0 rfl)
          exact absurd (h2.symm.trans hw.2) (by decide)
        · exact absurd ((hC_get_12 hw.1 rfl (by omega)).symm.trans hw.2) (by decide)
      exact not_isContained_labelGraph_of_isolated_pair (by omega) hC0 hC_get_rest 0
        ⟨1, by omega⟩ ⟨0, by omega⟩ hiso (Fin.ne_of_val_ne (by dsimp; omega))
        (fun x hx1 hx0 ↦ by
          have h1 := Fin.val_ne_of_ne hx1; have h0 := Fin.val_ne_of_ne hx0
          dsimp at h1 h0; omega)
        hK hsub
    · have hiso : ∀ w : Fin n, ¬ (C.labelGraph 1).Adj ⟨0, by omega⟩ w := fun w hw ↦ by
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hw
        by_cases h1 : w.1 = 1
        · exact absurd ((hC_get_01 hw.1 rfl h1).symm.trans hw.2) (by decide)
        · have hw0 : w.1 ≠ 0 := Fin.val_ne_of_ne hw.1.symm
          exact absurd ((hC_get_02 hw.1 rfl (by omega)).symm.trans hw.2) (by decide)
      exact not_isContained_labelGraph_of_isolated_pair (by omega) hC0 hC_get_rest 1
        ⟨0, by omega⟩ ⟨1, by omega⟩ hiso (Fin.ne_of_val_ne (by dsimp; omega))
        (fun x hx0 hx1 ↦ by
          have h0 := Fin.val_ne_of_ne hx0; have h1 := Fin.val_ne_of_ne hx1
          dsimp at h0 h1; omega)
        hK hsub
    · classical
      have h3 : 3 ≤ K.edgeFinset.card :=
        three_le_card_edgeFinset_of_isVertexConnected_two (G := K) (by omega : 2 ≤ ℓ) hK
      obtain ⟨f⟩ := hsub
      have hle : K.edgeFinset.card ≤ (C.labelGraph 2).edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
        exact Fintype.card_le_of_injective _ f.mapEdgeSet.injective
      have hsub2 : (C.labelGraph 2).edgeFinset ⊆
          ({s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} : Finset (Sym2 (Fin n))) := by
        intro ed hed
        induction ed using Sym2.inductionOn with | hf x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hed
        have hc := hed.2
        dsimp only [C] at hc
        rw [SimpleGraph.EdgeLabeling.get_mk] at hc
        split_ifs at hc with h01 h0 h1
        · rcases h01 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · have hx' : x = ⟨0, by omega⟩ := Fin.ext hx
            have hy' : y = ⟨1, by omega⟩ := Fin.ext hy
            simp [hx', hy']
          · have hx' : x = ⟨1, by omega⟩ := Fin.ext hx
            have hy' : y = ⟨0, by omega⟩ := Fin.ext hy
            simp [hx', hy']
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · dsimp only [fC0] at hc
          split_ifs at hc with heq
          · exact absurd hc (by decide)
          · have : (C0.get ⟨x.1 - 2, by omega⟩ ⟨y.1 - 2, by omega⟩ heq).1 < 2 := Fin.isLt _
            have := congrArg Fin.val hc; dsimp at this; omega
      have hcard1 : (C.labelGraph 2).edgeFinset.card ≤ 1 :=
        (Finset.card_le_card hsub2).trans (by simp)
      omega

/-- Upper bound of Case 1 (`k = 3`, `3 ≤ ℓ`):
`gr_3(K_{1,3} : ℱ^ℓ) ≤ (4 + √(11 / 3)) * (ℓ - 1)`. -/
theorem gallaiRamseyConnectivity_three_clawGraph_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (gallaiRamseyConnectivity 3 clawGraph ℓ : ℝ) ≤
      (4 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
  classical
  let X : ℝ := (4 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ)
  let N : ℕ := Nat.floor X
  have hs_gt := sqrt_eleven_thirds_gt_nineteen_tenths
  have hXpos : 0 ≤ X := by positivity
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le hXpos
  have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hN4 : 4 ≤ N := by
    have hℓR : (2 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ - 1)
    have h10 : (10 : ℝ) < X := by dsimp only [X]; nlinarith
    by_contra! hlt
    have : (N : ℝ) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
    linarith
  have hNb : basicLowerBound 3 ≤ N := by rw [basicLowerBound_three_eq]; omega
  have hmem_le : gallaiRamseyConnectivity 3 clawGraph ℓ ≤ N := by
    rw [gallaiRamseyConnectivity_def]
    refine gallaiRamseyNumber_le_of_mem clawGraph (by omega : 1 ≤ N)
      ((exists_isExactEdgeLabeling_fin_iff (by decide)).mpr hNb) fun C hC ↦ ?_
    by_cases hrain : HasRainbowCopy clawGraph C
    · exact Or.inl hrain
    · right
      have hG1 := isG1Coloring_of_not_hasRainbowCopy_clawGraph_fin_three hN4 hC hrain
      rw [isG1Coloring_iff] at hG1
      obtain ⟨σ, P, hpart, _, hcross, hwithin⟩ := hG1
      let S : Fin 3 → Finset (Fin N) := fun j ↦ Finset.univ.filter (· ∈ P j)
      have hS_disj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S :=
        fun a _ b _ hab ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxa hxb
        obtain ⟨_, _, huniq⟩ := hpart x
        exact hab ((huniq a (Finset.mem_filter.mp hxa).2).trans
          (huniq b (Finset.mem_filter.mp hxb).2).symm)
      have hS_uni : (Finset.univ : Finset (Fin 3)).biUnion S = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true, S]
        obtain ⟨j, hj, _⟩ := hpart x; exact ⟨j, hj⟩
      have hS_sum : ∑ j : Fin 3, (S j).card = N := by
        rw [← Finset.card_biUnion hS_disj, hS_uni, Finset.card_univ, Fintype.card_fin]
      obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 3 ↦ (S j).card)
        ⟨0, Finset.mem_univ 0⟩
      let i : Fin 3 := s + 1
      have hsi : s ≠ i := by fin_cases s <;> decide
      have hsi1 : s ≠ i + 1 := by fin_cases s <;> decide
      have hii1 : i ≠ i + 1 := by fin_cases s <;> decide
      have hsum_eq : (S s).card + (S i).card + (S (i + 1)).card = N := by
        rw [Fin.sum_univ_three] at hS_sum
        fin_cases s <;> dsimp [i] at * <;> omega
      by_cases hbig : ℓ ≤ (S i).card ∧ ℓ ≤ (S (i + 1)).card
      · let I : Finset (Fin 3) := {i, i + 1}
        have hadj : ∀ ⦃a b : Fin 3⦄, a ∈ I → b ∈ I → a ≠ b →
            (C.labelGraph (σ i)).IsCompleteBetween (S a : Set (Fin N)) (S b : Set (Fin N)) := by
          intro a b ha hb hab x hx y hy
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
          have hxP : x ∈ P a := (Finset.mem_filter.mp hx).2
          have hyP : y ∈ P b := (Finset.mem_filter.mp hy).2
          have hxy : x ≠ y := fun heq ↦ by
            subst heq; obtain ⟨_, _, huniq⟩ := hpart x
            exact hab ((huniq a hxP).trans (huniq b hyP).symm)
          rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
          refine ⟨hxy, ?_⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hcross i hxy hxP hyP
          · exact (top_get_symm C hxy).trans (hcross i hxy.symm hyP hxP)
          · exact absurd rfl hab
        have hI_card : (I.biUnion S).card = (S i).card + (S (i + 1)).card := by
          rw [Finset.card_biUnion (hS_disj.subset (Finset.subset_univ _)), Finset.sum_pair hii1]
        have hcomp : ∀ a ∈ I, ℓ ≤ (I.biUnion S).card - (S a).card := fun a ha ↦ by
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> omega
        exact hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce.mpr
          ⟨σ i, I.biUnion S, isVertexConnected_induce_multipartite I S hadj (by omega) hcomp⟩
      · have hs_le : (S s).card ≤ ℓ - 1 := by
          have h1 := hs_min i (Finset.mem_univ i)
          have h2 := hs_min (i + 1) (Finset.mem_univ (i + 1))
          omega
        let U : Finset (Fin N) := S i ∪ S (i + 1)
        have hU_card : U.card = (S i).card + (S (i + 1)).card :=
          Finset.card_union_of_disjoint
            (hS_disj (Finset.mem_univ i) (Finset.mem_univ (i + 1)) hii1)
        have hU_gt : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (U.card : ℝ) := by
          have hNs : U.card + (S s).card = N := by omega
          have hNsR : (U.card : ℝ) + ((S s).card : ℝ) = (N : ℝ) := by exact_mod_cast hNs
          have hsR : ((S s).card : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hs_le
          dsimp only [X] at hX_lt; linarith
        let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
        let emb : Fin U.card ↪ Fin N := eU.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
        let g : SimpleGraph.Copy (⊤ : SimpleGraph (Fin U.card)) (⊤ : SimpleGraph (Fin N)) :=
          ⟨⟨emb, fun {a b} hab ↦ emb.injective.ne hab⟩, emb.injective⟩
        let CU := SimpleGraph.EdgeLabeling.pullback C g.toHom
        let f : Fin 3 → Fin 2 := fun c ↦ if c = σ i then 1 else 0
        have hmem_U : ∀ u : Fin U.card, g u ∈ P i ∨ g u ∈ P (i + 1) := fun u ↦ by
          rcases Finset.mem_union.mp (eU u).2 with h | h
          · exact Or.inl (Finset.mem_filter.mp h).2
          · exact Or.inr (Finset.mem_filter.mp h).2
        have hcol_s : ∀ ⦃u v : Fin U.card⦄ (huv : u ≠ v),
            CU.get u v huv = σ s → g u ∈ P i := fun u v huv hc ↦ by
          have hg_ne : g u ≠ g v := g.injective.ne huv
          have hc' : C.get (g u) (g v) hg_ne = σ s := hc
          rcases hmem_U u with hu | hu <;> rcases hmem_U v with hv | hv
          · exact hu
          · exact absurd ((hcross i hg_ne hu hv).symm.trans hc') (σ.injective.ne hsi.symm)
          · exact absurd ((hcross i hg_ne.symm hv hu).symm.trans
              ((top_get_symm C hg_ne.symm).trans hc')) (σ.injective.ne hsi.symm)
          · rcases hwithin i hg_ne hu hv with h1 | h2
            · exact absurd (h1.symm.trans hc') (σ.injective.ne hsi.symm)
            · exact absurd (h2.symm.trans hc') (σ.injective.ne hsi1.symm)
        have hcol_i1 : ∀ ⦃u v : Fin U.card⦄ (huv : u ≠ v),
            CU.get u v huv = σ (i + 1) → g u ∈ P (i + 1) := fun u v huv hc ↦ by
          have hg_ne : g u ≠ g v := g.injective.ne huv
          have hc' : C.get (g u) (g v) hg_ne = σ (i + 1) := hc
          rcases hmem_U u with hu | hu <;> rcases hmem_U v with hv | hv
          · have hu' : g u ∈ P (s + 1) := hu
            have hv' : g v ∈ P (s + 1) := hv
            rcases hwithin s hg_ne hu' hv' with h1 | h2
            · exact absurd (h1.symm.trans hc') (σ.injective.ne hsi1)
            · exact absurd (h2.symm.trans hc') (σ.injective.ne hii1)
          · exact absurd ((hcross i hg_ne hu hv).symm.trans hc') (σ.injective.ne hii1)
          · exact hu
          · exact hu
        have hdisj_si1 : Disjoint (colorIncidentVerts CU (σ s))
            (colorIncidentVerts CU (σ (i + 1))) := by
          rw [Set.disjoint_left]
          intro u hu hw
          rw [mem_colorIncidentVerts_iff] at hu hw
          obtain ⟨v, huv⟩ := hu
          obtain ⟨w, huw⟩ := hw
          rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at huv huw
          obtain ⟨_, _, huniq⟩ := hpart (g u)
          exact hii1 ((huniq i (hcol_s huv.1 huv.2)).trans
            (huniq (i + 1) (hcol_i1 huw.1 huw.2)).symm)
        have hdisj : ∀ ⦃c₁ c₂ : Fin 3⦄, f c₁ = f c₂ → c₁ ≠ c₂ →
            Disjoint (colorIncidentVerts CU c₁) (colorIncidentVerts CU c₂) := by
          intro c₁ c₂ hfeq hcne
          have hc_cases : ∀ c : Fin 3, c ≠ σ i → c = σ s ∨ c = σ (i + 1) := fun c hc ↦ by
            have ha_cases :
                ∀ x y : Fin 3, y = x + 1 → ∀ a : Fin 3, a ≠ y → a = x ∨ a = y + 1 := by
              intro x y hy a ha; subst hy; fin_cases x <;> fin_cases a <;> revert ha <;> decide
            exact (ha_cases s i rfl (σ.symm c)
              (fun h ↦ hc (by rw [← h, σ.apply_symm_apply]))).imp
              (fun h ↦ by rw [← h, σ.apply_symm_apply])
              (fun h ↦ by rw [← h, σ.apply_symm_apply])
          have hc1_ne : c₁ ≠ σ i := fun h1 ↦ by
            have h2 : c₂ ≠ σ i := fun h2 ↦ hcne (h1.trans h2.symm)
            dsimp only [f] at hfeq; simp [h1, h2] at hfeq
          have hc2_ne : c₂ ≠ σ i := fun h2 ↦ by
            dsimp only [f] at hfeq; simp [hc1_ne, h2] at hfeq
          rcases hc_cases c₁ hc1_ne with rfl | rfl <;> rcases hc_cases c₂ hc2_ne with rfl | rfl
          · exact absurd rfl hcne
          · exact hdisj_si1
          · exact hdisj_si1.symm
          · exact absurd rfl hcne
        obtain ⟨c', m, H, hH, hsub⟩ :=
          matula_two_color_ramsey_upper_isContained_of_lt hℓ hU_gt (CU.compRight f)
        have hmCU : HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) CU :=
          hasMonochromaticFamilyCopy_vertexConnectedFamily_of_merge_disjoint_parts
            (by omega) hdisj
            (hasMonochromaticFamilyCopy_iff.mpr
              ⟨c', m, H, vertexConnectedFamily_iff.mpr hH, hsub⟩)
        exact hmCU.pullback g
  exact le_trans (by exact_mod_cast hmem_le) hN_le

end CaseOne

/-! ### 4. Exact Values (`k ≥ 4`), Monotone Threshold Bounds, Refutation, and Benchmarks -/

section CasesTwoThreeAndBenchmarks

/-- Exact value of `gr_k(K_{1,3} : ℱ^ℓ)` for all `k ≥ 4` and all `ℓ : ℕ`: since
`basicLowerBound k < 2 * (k - 1)`, every exact `k`-coloring of `K_{basicLowerBound k}` already
contains a rainbow `clawGraph`. -/
theorem gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound {k ℓ : ℕ} (hk : 4 ≤ k) :
    gallaiRamseyConnectivity k clawGraph ℓ = basicLowerBound k := by
  rw [gallaiRamseyConnectivity_def]
  apply le_antisymm _ (basicLowerBound_le_gallaiRamseyNumber clawGraph (by omega)
    (exists_vertexConnectedFamily ℓ))
  refine gallaiRamseyNumber_le_of_mem clawGraph
    (le_trans (by decide : 1 ≤ 2) (two_le_basicLowerBound (by omega)))
    ((exists_isExactEdgeLabeling_fin_iff (by omega)).mpr le_rfl) fun C hC ↦ ?_
  exact Or.inl (hasRainbowCopy_clawGraph_of_lt_two_mul_sub_one hk
    (basicLowerBound_lt_two_mul_sub_one hk) hC)

/-- Every exact `k`-edge-coloring of `K_n` with `n > (3 + √(11 / 3)) * (ℓ - 1) - 1` (`ℓ ≥ 3`,
`k ≥ 4`) contains either a rainbow `clawGraph` or a monochromatic `ℓ`-connected subgraph. -/
theorem forall_rainbow_or_vertexConnected_of_case2 {k ℓ n : ℕ} (hℓ : 3 ≤ ℓ) (hk4 : 4 ≤ k)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy clawGraph C ∨ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  by_cases hrain : HasRainbowCopy clawGraph C
  · exact Or.inl hrain
  · right
    obtain ⟨d, hdom, _⟩ := exists_isDominantColor_of_not_hasRainbowCopy_clawGraph hk4 hC hrain
    let f : Fin k → Fin 2 := fun c ↦ if c = d then 0 else 1
    have hdisj : ∀ ⦃c₁ c₂ : Fin k⦄, f c₁ = f c₂ → c₁ ≠ c₂ →
        Disjoint (colorIncidentVerts C c₁) (colorIncidentVerts C c₂) := by
      intro c₁ c₂ hfeq hcne
      have hc1 : c₁ ≠ d := fun h ↦ by
        have hc2 : c₂ ≠ d := fun h2 ↦ hcne (h.trans h2.symm)
        dsimp only [f] at hfeq; simp [h, hc2] at hfeq
      have hc2 : c₂ ≠ d := fun h2 ↦ by
        dsimp only [f] at hfeq; simp [hc1, h2] at hfeq
      exact (isDominantColor_def C d ▸ hdom) hc1 hc2 hcne
    obtain ⟨c', m, H, hH, hsub⟩ :=
      matula_two_color_ramsey_upper_isContained_of_lt hℓ hn (C.compRight f)
    exact hasMonochromaticFamilyCopy_vertexConnectedFamily_of_merge_disjoint_parts
      (by omega) hdisj
      (hasMonochromaticFamilyCopy_iff.mpr ⟨c', m, H, vertexConnectedFamily_iff.mpr hH, hsub⟩)

/-- Case 2 upper bound (`4 ≤ k ≤ ⌈ℓ / 2⌉ + 1`, `3 ≤ ℓ`):
`gr_k(K_{1,3} : ℱ^ℓ) ≤ (3 + √(11 / 3)) * (ℓ - 1)`. -/
theorem gallaiRamseyConnectivity_clawGraph_case2_le {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk4 : 4 ≤ k)
    (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    (gallaiRamseyConnectivity k clawGraph ℓ : ℝ) ≤
      (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
  have h2k : 2 * (k - 2) ≤ ℓ - 1 := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one
    (by omega) hk_ub
  have hlt : basicLowerBound k < 2 * (k - 1) := basicLowerBound_lt_two_mul_sub_one hk4
  have hle_ℓ : gallaiRamseyConnectivity k clawGraph ℓ ≤ ℓ := by
    rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound hk4]
    omega
  have hs_gt := sqrt_eleven_thirds_gt_nineteen_tenths
  have hℓ5 : 5 ≤ ℓ := by omega
  have hℓR : (ℓ : ℝ) ≤ (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
    have h1 : (4 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ ℓ - 1)
    have hℓ_eq : (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) + 1 := by
      have : ℓ = (ℓ - 1) + 1 := by omega
      exact_mod_cast this
    nlinarith
  exact le_trans (by exact_mod_cast hle_ℓ) hℓR

/-- Monotone-threshold lower bound for Case 2 (`3 ≤ ℓ`, `4 ≤ k ≤ ⌈ℓ / 2⌉ + 1`): any threshold
`n₀` forcing rainbow `K_{1,3}` or monochromatic `ℱ^ℓ` for all `n ≥ n₀` satisfies `2 * ℓ ≤ n₀`. -/
theorem two_mul_le_of_forall_ge_rainbow_or_vertexConnected {k ℓ n₀ : ℕ} (hℓ : 3 ≤ ℓ)
    (hk4 : 4 ≤ k) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1)
    (hall : ∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      IsExactEdgeLabeling C →
        HasRainbowCopy clawGraph C ∨ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) :
    2 * ℓ ≤ n₀ := by
  by_contra! hlt
  have h2k : 2 * (k - 2) ≤ ℓ - 1 := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one
    (by omega) hk_ub
  obtain ⟨C, hCex, hdom, hno⟩ := exists_dominantColor_avoiding_vertexConnectedFamily hk4 h2k
  exact (hall (2 * ℓ - 1) (by omega) C hCex).elim
    (not_hasRainbowCopy_clawGraph_of_isDominantColor hdom) hno

/-- Case 3 monotone dichotomy (`⌈ℓ / 2⌉ + 2 ≤ k`, `3 ≤ ℓ`): for every `n`, every exact
`k`-edge-coloring of `K_n` contains a rainbow `clawGraph` or a monochromatic `ℓ`-connected
subgraph. -/
theorem forall_rainbow_or_vertexConnected_of_case3 {k ℓ n : ℕ} (hℓ : 3 ≤ ℓ)
    (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy clawGraph C ∨ HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C := by
  classical
  have hℓ2k : ℓ ≤ 2 * (k - 2) := le_two_mul_sub_two_of_ceil_half_add_two_le hk_lb
  have hk4 : 4 ≤ k := by omega
  by_cases hsmall : n < 2 * (k - 1)
  · exact Or.inl (hasRainbowCopy_clawGraph_of_lt_two_mul_sub_one hk4 hsmall hC)
  · by_cases hrain : HasRainbowCopy clawGraph C
    · exact Or.inl hrain
    · right
      obtain ⟨d, _, hpart_dom⟩ :=
        exists_isDominantColor_of_not_hasRainbowCopy_clawGraph hk4 hC hrain
      rw [isDominantColorPartition_def] at hpart_dom
      obtain ⟨Q, hQpart, hQwithin, hQcross⟩ := hpart_dom
      let I : Finset (Fin k) := Finset.univ.erase d
      let parts : Fin k → Finset (Fin n) := fun j ↦ Finset.univ.filter (· ∈ Q j)
      have hdisj : (I : Set (Fin k)).PairwiseDisjoint parts := fun a _ b _ hab ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxa hxb
        obtain ⟨_, _, huniq⟩ := hQpart x
        exact hab ((huniq a (Finset.mem_filter.mp hxa).2).trans
          (huniq b (Finset.mem_filter.mp hxb).2).symm)
      have hadj : ∀ ⦃i j : Fin k⦄, i ∈ I → j ∈ I → i ≠ j →
          (C.labelGraph d).IsCompleteBetween (parts i : Set (Fin n)) (parts j : Set (Fin n)) := by
        intro i j _ _ hij x hx y hy
        have hxQ : x ∈ Q i := (Finset.mem_filter.mp hx).2
        have hyQ : y ∈ Q j := (Finset.mem_filter.mp hy).2
        have hxy : x ≠ y := fun heq ↦ by
          subst heq; obtain ⟨_, _, huniq⟩ := hQpart x
          exact hij ((huniq i hxQ).trans (huniq j hyQ).symm)
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
        exact ⟨hxy, hQcross hxy i j hij hxQ hyQ⟩
      have htwo : ∀ i ∈ I, 2 ≤ (parts i).card := fun i hi ↦ by
        have hid : i ≠ d := (Finset.mem_erase.mp hi).1
        have hnc := two_le_ncard_parts_of_isDominantColorPartition hC hQpart hQwithin hQcross hid
        have hcoe : (parts i : Set (Fin n)) = Q i := by ext x; simp [parts]
        have hcard : (Q i).ncard = (parts i).card := by rw [← hcoe, Set.ncard_coe_finset]
        omega
      have hI_card : I.card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
      have hsum : 2 * (k - 1) ≤ (I.biUnion parts).card := by
        rw [Finset.card_biUnion hdisj]
        have h1 : ∑ _i ∈ I, 2 ≤ ∑ i ∈ I, (parts i).card := Finset.sum_le_sum htwo
        rw [Finset.sum_const, hI_card, smul_eq_mul, mul_comm] at h1
        exact h1
      have hlen : ℓ + 1 ≤ (I.biUnion parts).card := by omega
      have hI : ℓ ≤ 2 * (I.card - 1) := by rw [hI_card]; omega
      exact hasMonochromaticFamilyCopy_vertexConnectedFamily_iff_induce.mpr
        ⟨d, I.biUnion parts, isVertexConnected_induce_multipartite_of_two_le I parts hdisj hadj
          htwo hlen hI⟩

/-- Case 3 (`⌈ℓ / 2⌉ + 2 ≤ k`, `3 ≤ ℓ`): `gr_k(K_{1,3} : ℱ^ℓ) = ⌈(1 + √(1 + 8k)) / 2⌉`. -/
theorem gallaiRamseyConnectivity_clawGraph_case3_eq {k ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hk_lb : Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k) :
    gallaiRamseyConnectivity k clawGraph ℓ = basicLowerBound k := by
  have hℓ2k := le_two_mul_sub_two_of_ceil_half_add_two_le hk_lb
  exact gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound (by omega)

/-- Every parameter pair `(k, ℓ)` in Case 2 satisfies `gr_k(K_{1,3} : ℱ^ℓ) < 2 * ℓ`, directly
contradicting the lower bound `2 * ℓ ≤ gr_k(K_{1,3} : ℱ^ℓ)` claimed in Case 2 of `\label{K13}`. -/
theorem gallaiRamseyConnectivity_clawGraph_lt_two_mul_of_case2 {k ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hk4 : 4 ≤ k) (hk_ub : k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1) :
    gallaiRamseyConnectivity k clawGraph ℓ < 2 * ℓ := by
  have h2k := two_mul_sub_two_le_sub_one_of_le_ceil_half_add_one (by omega) hk_ub
  have hlt := basicLowerBound_lt_two_mul_sub_one hk4
  rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound hk4]
  omega

/-- Non-vacuity witness showing the Case 2 hypotheses (`3 ≤ ℓ ∧ 4 ≤ k ∧ k ≤ ⌈ℓ / 2⌉ + 1`) are
jointly inhabited (e.g. by `k = 4, ℓ = 5`). -/
theorem exists_case2_hypothesis_witness :
    ∃ k ℓ : ℕ, 3 ≤ ℓ ∧ 4 ≤ k ∧ k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 := by
  refine ⟨4, 5, by decide, by decide, ?_⟩
  have hge3 : 3 ≤ Nat.ceil (((5 : ℕ) : ℝ) / 2) := Nat.lt_ceil.mpr (by norm_num)
  omega

/-- Disproof of the literal Case 2 lower bound in Theorem `\label{K13}` (lines 314–315) under
standard Lean axioms. -/
theorem not_theorem_K13_case2_lower_literal :
    ¬ (∀ k ℓ : ℕ, 3 ≤ ℓ → 4 ≤ k → k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 →
      2 * ℓ ≤ gallaiRamseyConnectivity k clawGraph ℓ) := by
  intro hall
  obtain ⟨k, ℓ, hℓ, hk4, hk_ub⟩ := exists_case2_hypothesis_witness
  exact (gallaiRamseyConnectivity_clawGraph_lt_two_mul_of_case2 hℓ hk4 hk_ub).not_ge
    (hall k ℓ hℓ hk4 hk_ub)

/-- Bundled Section 3 Theorem `\label{K13}` (with the Case 2 lower bound repaired to the monotone
threshold `n₀` for all `n ≥ n₀`, together with the exact literal `basicLowerBound k` value for all
`k ≥ 4`). -/
theorem gallaiRamseyConnectivity_clawGraph_bounds {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (k = 3 →
      4 * (ℓ - 2) + 3 ≤ gallaiRamseyConnectivity 3 clawGraph ℓ ∧
        (gallaiRamseyConnectivity 3 clawGraph ℓ : ℝ) ≤
          (4 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ)) ∧
    (4 ≤ k → k ≤ Nat.ceil ((ℓ : ℝ) / 2) + 1 →
      gallaiRamseyConnectivity k clawGraph ℓ = basicLowerBound k ∧
      (gallaiRamseyConnectivity k clawGraph ℓ : ℝ) ≤
        (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ∧
      (∀ n₀ : ℕ,
        (∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy clawGraph C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C) →
        2 * ℓ ≤ n₀) ∧
      (∀ n : ℕ,
        (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ) →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy clawGraph C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C)) ∧
    (Nat.ceil ((ℓ : ℝ) / 2) + 2 ≤ k →
      gallaiRamseyConnectivity k clawGraph ℓ = basicLowerBound k ∧
      (∀ n : ℕ, basicLowerBound k ≤ n →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          IsExactEdgeLabeling C →
            HasRainbowCopy clawGraph C ∨
              HasMonochromaticFamilyCopy (vertexConnectedFamily ℓ) C)) := by
  refine ⟨fun _ ↦ ⟨le_gallaiRamseyConnectivity_three_clawGraph hℓ,
    gallaiRamseyConnectivity_three_clawGraph_le hℓ⟩, fun hk4 hk_ub ↦ ?_, fun hk_lb ↦ ?_⟩
  · refine ⟨gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound hk4,
      gallaiRamseyConnectivity_clawGraph_case2_le hℓ hk4 hk_ub,
      fun n₀ hall ↦ two_mul_le_of_forall_ge_rainbow_or_vertexConnected hℓ hk4 hk_ub hall,
      fun n hn C hC ↦ forall_rainbow_or_vertexConnected_of_case2 hℓ hk4 (by linarith) C hC⟩
  · exact ⟨gallaiRamseyConnectivity_clawGraph_case3_eq hℓ hk_lb,
      fun n _ C hC ↦ forall_rainbow_or_vertexConnected_of_case3 hℓ hk_lb C hC⟩

/-- Concrete benchmark: `gr_4(K_{1,3} : ℱ^3) = 4`. -/
theorem gallaiRamseyConnectivity_clawGraph_four_three :
    gallaiRamseyConnectivity 4 clawGraph 3 = 4 := by
  rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound (by decide), basicLowerBound_four_eq]

/-- Concrete benchmark: `gr_4(K_{1,3} : ℱ^4) = 4`. -/
theorem gallaiRamseyConnectivity_clawGraph_four_four :
    gallaiRamseyConnectivity 4 clawGraph 4 = 4 := by
  rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound (by decide), basicLowerBound_four_eq]

/-- Concrete benchmark: `gr_4(K_{1,3} : ℱ^5) = 4` (witnessing `gr_4(K_{1,3} : ℱ^5) < 2 * 5`). -/
theorem gallaiRamseyConnectivity_clawGraph_four_five :
    gallaiRamseyConnectivity 4 clawGraph 5 = 4 := by
  rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound (by decide), basicLowerBound_four_eq]

/-- Concrete benchmark: `gr_5(K_{1,3} : ℱ^5) = 4`. -/
theorem gallaiRamseyConnectivity_clawGraph_five_five :
    gallaiRamseyConnectivity 5 clawGraph 5 = 4 := by
  rw [gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound (by decide), basicLowerBound_five_eq]

/-- Concrete non-monotonicity of `gallaiRamseyConnectivity` at `ℓ = 3`: `gr_4 = 4 < 7 ≤ gr_3`. -/
theorem gallaiRamseyConnectivity_clawGraph_four_three_lt :
    gallaiRamseyConnectivity 4 clawGraph 3 < gallaiRamseyConnectivity 3 clawGraph 3 := by
  have h1 := gallaiRamseyConnectivity_clawGraph_four_three
  have h2 := le_gallaiRamseyConnectivity_three_clawGraph (ℓ := 3) (by decide)
  omega

/-- Concrete non-monotonicity of `gallaiRamseyConnectivity` at `ℓ = 5`: `gr_4 = 4 < 15 ≤ gr_3`. -/
theorem gallaiRamseyConnectivity_clawGraph_four_five_lt :
    gallaiRamseyConnectivity 4 clawGraph 5 < gallaiRamseyConnectivity 3 clawGraph 5 := by
  have h1 := gallaiRamseyConnectivity_clawGraph_four_five
  have h2 := le_gallaiRamseyConnectivity_three_clawGraph (ℓ := 5) (by decide)
  omega

/-- Concrete non-monotonicity of the monotone (`∀ n ≥ n₀`) threshold at `ℓ = 5` between `k = 5`
(`n₀ = 4` suffices) and `k = 4` (`10 ≤ n₀` required via `K_9`). -/
theorem monotoneThreshold_clawGraph_five_five_lt_four_five :
    (∀ n : ℕ, 4 ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 5),
      IsExactEdgeLabeling C →
        HasRainbowCopy clawGraph C ∨ HasMonochromaticFamilyCopy (vertexConnectedFamily 5) C) ∧
    (∀ n₀ : ℕ,
      (∀ n : ℕ, n₀ ≤ n → ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 4),
        IsExactEdgeLabeling C →
          HasRainbowCopy clawGraph C ∨ HasMonochromaticFamilyCopy (vertexConnectedFamily 5) C) →
      10 ≤ n₀) := by
  refine ⟨fun n _ C hC ↦ ?_, fun n₀ hall ↦ ?_⟩
  · have hceil : Nat.ceil (((5 : ℕ) : ℝ) / 2) + 2 ≤ 5 := by
      have h1 : Nat.ceil (((5 : ℕ) : ℝ) / 2) ≤ 3 := Nat.ceil_le.mpr (by norm_num)
      omega
    exact forall_rainbow_or_vertexConnected_of_case3 (by decide : 3 ≤ 5) hceil C hC
  · have hceil : 4 ≤ Nat.ceil (((5 : ℕ) : ℝ) / 2) + 1 := by
      have hge3 : 3 ≤ Nat.ceil (((5 : ℕ) : ℝ) / 2) := Nat.lt_ceil.mpr (by norm_num)
      omega
    exact two_mul_le_of_forall_ge_rainbow_or_vertexConnected (by decide : 3 ≤ 5) (by decide)
      hceil hall

end CasesTwoThreeAndBenchmarks

end Papers.arxiv_2601_13944
