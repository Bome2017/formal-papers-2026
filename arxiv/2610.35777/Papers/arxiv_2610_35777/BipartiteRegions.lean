/-
Formalization of "P-stable degree sequence regions for bipartite and directed graphs"
by Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Source: https://arxiv.org/abs/2610.35777
Copyright (c) 2026 Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Modifications: adapted and formalized in Lean 4 (AI-generated formalization).
This formalization is provided without warranties of any kind, and no endorsement
by the original authors or copyright holders is implied.
-/

module

public import Papers.arxiv_2610_35777.LegCharacterization
public import Papers.arxiv_2610_35777.PStability

/-!
# Fully Graphic Bipartite Regions

Sufficient parameter conditions for basic, simple, and very simple bipartite bidegree sequence
regions to be fully bipartite graphic (Section 5.1 of `arXiv:2610.35777`):

1. **Bipartite `LEG` automatic regimes and Zverovich--Zverovich characterization**: automatic
   bipartite graphicality of `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` when `δ₁ ≤ α`, `α < δ₂`,
   `γ₁ ≤ β`, or `β < γ₂`, together with the two-inequality characterization at `k = α` and
   `k = α + 1`.
2. **`LEG` parameter conditions (`lem:alpha+1`)**: sufficient conditions on `(α, β)` (including the
   boundary sharpenings at `α = δ₁ - 1` and `β = γ₁ - 1`) for `basicBipartiteRegion` to be fully
   bipartite graphic.
3. **Area-sum criterion for very simple regions (`th:b-fully1`)**: replacing the maximum in `(PS1)`
   by the sum `γ₂ * (n - δ₁) + δ₂ * (m - γ₁) - 3`, including full boundary analysis at `α = δ₂`
   and `β = γ₂`.
4. **Degree-sum lower bound (`th:fully2`), quadratic criterion (`th:fully5`), and discriminant
   sqrt-interval criterion (`cor:verysimple_fg`)**: explicit `α, β`-free sufficient conditions for
   basic, simple, and very simple bipartite regions, plus concrete non-degenerate witnesses, strict
   separation from `(PS1)`, `(PS2)`, and `th:b-fully1`, and end-to-end `(n * m)^5` perturbation
   corollaries.

### Formalization conventions

- Algebraic difference inequalities in `lem:alpha+1`, `th:b-fully1`, and `th:fully5` are stated
  over `ℤ` using `(· : ℤ)` casts so `-` is exact integer subtraction rather than truncated `ℕ`
  subtraction.
- The discriminant criterion `cor:verysimple_fg` is stated over `ℝ` with `Real.sqrt` guarded by the
  explicit hypothesis `((δ₁ : ℝ) - δ₂) + ((γ₁ : ℝ) - γ₂) ≤ (δ₂ : ℝ) * ((m : ℝ) - γ₁)` and
  `δ₁ ≤ n`.

## Main declarations

In `namespace Papers.«arxiv-2610.35777»`:

- `isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha`,
  `isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂`,
  `isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta`,
  `isBipartiteGraphic_legSeq_of_legBeta_lt_gamma₂`,
  `isBipartiteGraphic_legSeq_iff`
- `isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha`,
  `isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha_eq_pred`,
  `isFullyBipartiteGraphic_basicBipartiteRegion_of_legBeta_eq_pred`
- `isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum`
- `isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum`,
  `isFullyBipartiteGraphic_iUnion_of_mul_le_sum`
- `isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic`,
  `isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds`
- `area_sum_strictly_extends_ps1_witness`,
  `sqrt_bounds_strictly_extends_area_sum_witness`,
  `mul_le_sum_strictly_extends_ps2_witness`,
  `quadratic_basicBipartiteRegion_witness`
- `bipartitePerturbationRatio_le_of_area_sum`,
  `isPolyStableOn_verySimpleBipartiteRegion_of_area_sum`,
  `bipartitePerturbationRatio_le_of_mul_le_sum`,
  `bipartitePerturbationRatio_le_of_quadratic`,
  `bipartitePerturbationRatio_le_of_sqrt_bounds`

## Source correspondence

- `paper2-arXiv.tex`, Section `\label{sec:fully-bipart}`:
  - `\label{eq:alap1}`, `\label{eq:alap2}`: `isBipartiteGraphic_legSeq_iff`.
  - `\label{lem:alpha+1}`, `\label{eq:strong2}`, `\label{eq:strong2b}`:
    `isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha`,
    `isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha_eq_pred`,
    `isFullyBipartiteGraphic_basicBipartiteRegion_of_legBeta_eq_pred`.
  - `\label{th:b-fully1}`, `\label{eq:PB2'}`, `\label{fig1}`:
    `isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum`,
    `area_sum_strictly_extends_ps1_witness`.
  - `\label{th:fully2}`, `\label{eq:biproot2}`:
    `isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum`,
    `isFullyBipartiteGraphic_iUnion_of_mul_le_sum`,
    `mul_le_sum_strictly_extends_ps2_witness`.
  - `\label{th:fully5}`, `\label{eq:simplebipart}`:
    `isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic`,
    `quadratic_basicBipartiteRegion_witness`.
  - `\label{cor:verysimple_fg}`:
    `isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds`,
    `sqrt_bounds_strictly_extends_area_sum_witness`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2610_35777

open SimpleGraph

/-! ### 1. Automatic Regimes and Zverovich--Zverovich Characterization for Bipartite `LEG` Pairs -/

section BipartiteLEGCharacterization

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    #(univ.filter fun i : Fin n ↦ i.1 < k) = k := by
  have hbij : (univ.filter fun i : Fin n ↦ i.1 < k) = univ.map (Fin.castLEEmb hk) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma prefixSum_legSeq_alpha {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s, legSeq n γ₁ γ₂ s i) =
      legAlpha n γ₁ γ₂ s * γ₁ := by
  have hα : legAlpha n γ₁ γ₂ s < n := legAlpha_lt hγ hs_lo hs_hi
  have hconst : (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s, legSeq n γ₁ γ₂ s i) =
      ∑ _i ∈ univ.filter (fun i : Fin n ↦ i.1 < legAlpha n γ₁ γ₂ s), γ₁ :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hik := (mem_filter.mp hi).2
      simp [legSeq_apply, hik]
  rw [hconst, Finset.sum_const, smul_eq_mul, card_filter_lt_eq hα.le]

private lemma prefixSum_legSeq_alpha_succ {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    (∑ i : Fin n with i.1 < legAlpha n γ₁ γ₂ s + 1, legSeq n γ₁ γ₂ s i) =
      legAlpha n γ₁ γ₂ s * γ₁ + legGamma n γ₁ γ₂ s := by
  set α := legAlpha n γ₁ γ₂ s
  have hα : α < n := legAlpha_lt hγ hs_lo hs_hi
  have hfilt : (univ.filter fun i : Fin n ↦ i.1 < α + 1) =
      insert ⟨α, hα⟩ (univ.filter fun i : Fin n ↦ i.1 < α) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨α, hα⟩ : Fin n) ∉ univ.filter (fun i : Fin n ↦ i.1 < α) := by simp
  rw [hfilt, Finset.sum_insert hnot, prefixSum_legSeq_alpha hγ hs_lo hs_hi]
  have hmid : legSeq n γ₁ γ₂ s ⟨α, hα⟩ = legGamma n γ₁ γ₂ s := by simp [legSeq_apply, α]
  rw [hmid, add_comm]

private lemma sum_min_legSeq_eq {m δ₁ δ₂ s : ℕ} (hδ : δ₂ < δ₁) (hs_lo : m * δ₂ ≤ s)
    (hs_hi : s < m * δ₁) (k : ℕ) :
    (∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k) =
      legAlpha m δ₁ δ₂ s * min k δ₁ + min k (legGamma m δ₁ δ₂ s) +
        (m - 1 - legAlpha m δ₁ δ₂ s) * min k δ₂ := by
  set β := legAlpha m δ₁ δ₂ s
  have hβ : β < m := legAlpha_lt hδ hs_lo hs_hi
  let A : Finset (Fin m) := univ.filter fun j : Fin m ↦ j.1 < β
  let M : Finset (Fin m) := {⟨β, hβ⟩}
  let B : Finset (Fin m) := univ.filter fun j : Fin m ↦ β < j.1
  have hA_card : A.card = β := card_filter_lt_eq hβ.le
  have hAM_disj : Disjoint A M := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [A, M, mem_filter, mem_singleton, mem_univ, true_and] at h1 h2
    subst h2; exact lt_irrefl _ h1
  have hAMB_disj : Disjoint (A ∪ M) B := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [A, M, B, mem_union, mem_filter, mem_singleton, mem_univ, true_and] at hj1 hj2
    rcases hj1 with hj1 | hj1
    · omega
    · have := congrArg Fin.val hj1; dsimp at this; omega
  have hunion : A ∪ M ∪ B = (univ : Finset (Fin m)) := by
    ext j; simp only [A, M, B, mem_union, mem_filter, mem_singleton, mem_univ, true_and, iff_true]
    rcases lt_trichotomy j.1 β with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Fin.ext h2))
    · exact Or.inr h3
  have hB_card : B.card = m - 1 - β := by
    have hcard := Finset.card_union_of_disjoint hAMB_disj
    rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hAM_disj,
      hA_card, Finset.card_singleton] at hcard
    omega
  have hsumA : ∑ j ∈ A, min (legSeq m δ₁ δ₂ s j) k = β * min k δ₁ := by
    have hconst : ∑ j ∈ A, min (legSeq m δ₁ δ₂ s j) k = ∑ _j ∈ A, min k δ₁ :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j.1 < legAlpha m δ₁ δ₂ s := (mem_filter.mp hj).2
        simp [legSeq_apply, hjk, min_comm]
    rw [hconst, Finset.sum_const, smul_eq_mul, hA_card]
  have hsumM : ∑ j ∈ M, min (legSeq m δ₁ δ₂ s j) k = min k (legGamma m δ₁ δ₂ s) := by
    simp [M, legSeq_apply, β, min_comm]
  have hsumB : ∑ j ∈ B, min (legSeq m δ₁ δ₂ s j) k = (m - 1 - β) * min k δ₂ := by
    have hconst : ∑ j ∈ B, min (legSeq m δ₁ δ₂ s j) k = ∑ _j ∈ B, min k δ₂ :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hgt : legAlpha m δ₁ δ₂ s < j.1 := (mem_filter.mp hj).2
        simp [legSeq_apply, show ¬ j.1 < legAlpha m δ₁ δ₂ s by omega,
          show j.1 ≠ legAlpha m δ₁ δ₂ s by omega, min_comm]
    rw [hconst, Finset.sum_const, smul_eq_mul, hB_card]
  rw [← hunion, Finset.sum_union hAMB_disj, Finset.sum_union hAM_disj, hsumA, hsumM, hsumB]

private lemma legSeq_sum_int_eq {n γ₁ γ₂ s : ℕ} (hγ : γ₂ < γ₁) (hs_lo : n * γ₂ ≤ s)
    (hs_hi : s < n * γ₁) :
    (s : ℤ) = (legAlpha n γ₁ γ₂ s : ℤ) * γ₁ + legGamma n γ₁ γ₂ s +
      ((n : ℤ) - 1 - legAlpha n γ₁ γ₂ s) * γ₂ := by
  set α := legAlpha n γ₁ γ₂ s
  set γ := legGamma n γ₁ γ₂ s
  have hα : α < n := legAlpha_lt hγ hs_lo hs_hi
  have hdm : (γ₁ - γ₂) * α + (s - n * γ₂) % (γ₁ - γ₂) = s - n * γ₂ :=
    Nat.div_add_mod (s - n * γ₂) (γ₁ - γ₂)
  have hgam : γ = γ₂ + (s - n * γ₂) % (γ₁ - γ₂) := legGamma_eq_add_mod hγ hs_lo hs_hi
  have hnat : s = α * γ₁ + γ + (n - 1 - α) * γ₂ := by
    have halg : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = (γ₁ - γ₂) * α + n * γ₂ := by
      have h1 : α * γ₁ + (n - 1 - α) * γ₂ + γ₂ = α * γ₁ + (n - 1 - α + 1) * γ₂ := by ring
      have h2 : n - 1 - α + 1 = n - α := by omega
      rw [h1, h2]; zify [hγ.le, hα.le]; ring
    omega
  have hsub : ((n - 1 - α : ℕ) : ℤ) = (n : ℤ) - 1 - α := by omega
  have hcast : (s : ℤ) = ((α * γ₁ + γ + (n - 1 - α) * γ₂ : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  rw [hsub] at hcast
  exact hcast

private lemma dropIndex_legSeq_cases {n γ₁ γ₂ s k : ℕ}
    (hk : Matrix.IsDropIndex (legSeq n γ₁ γ₂ s) k) :
    k = n ∨ (1 ≤ legAlpha n γ₁ γ₂ s ∧ k = legAlpha n γ₁ γ₂ s) ∨
      k = legAlpha n γ₁ γ₂ s + 1 := by
  rw [Matrix.isDropIndex_iff] at hk
  rcases hk with ⟨hk1, _hkn, rfl | ⟨hk_lt, hdrop⟩⟩
  · exact Or.inl rfl
  · set α := legAlpha n γ₁ γ₂ s
    by_cases hk_lt_α : k < α
    · exfalso
      have h1 : legSeq n γ₁ γ₂ s ⟨k, hk_lt⟩ = γ₁ := by simp [legSeq_apply, α, hk_lt_α]
      have h0 : legSeq n γ₁ γ₂ s ⟨k - 1, by omega⟩ = γ₁ := by
        simp [legSeq_apply, show k - 1 < legAlpha n γ₁ γ₂ s by omega]
      rw [h1, h0] at hdrop
      exact lt_irrefl _ hdrop
    · by_cases hk_gt_α1 : α + 1 < k
      · exfalso
        have h1 : legSeq n γ₁ γ₂ s ⟨k, hk_lt⟩ = γ₂ := by
          simp [legSeq_apply, show ¬ k < legAlpha n γ₁ γ₂ s by omega,
            show k ≠ legAlpha n γ₁ γ₂ s by omega]
        have h0 : legSeq n γ₁ γ₂ s ⟨k - 1, by omega⟩ = γ₂ := by
          simp [legSeq_apply, show ¬ k - 1 < legAlpha n γ₁ γ₂ s by omega,
            show k - 1 ≠ legAlpha n γ₁ γ₂ s by omega]
        rw [h1, h0] at hdrop
        exact lt_irrefl _ hdrop
      · rcases eq_or_lt_of_le (Nat.not_lt.mp hk_lt_α) with rfl | hgt
        · exact Or.inr (Or.inl ⟨hk1, rfl⟩)
        · exact Or.inr (Or.inr (by omega))

/-- Automatic bipartite graphicality of `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` when
`δ₁ ≤ legAlpha n γ₁ γ₂ s` (`F = ∅` strengthens the strict `δ₁ < α` threshold to `δ₁ ≤ α`). -/
theorem isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hα : δ₁ ≤ legAlpha n γ₁ γ₂ s) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  set C := legSeq n γ₁ γ₂ s
  set D := legSeq m δ₁ δ₂ s
  have hC_sum : ∑ i, C i = s := legSeq_sum_eq hγ hsC_lo hsC_hi
  have hD_sum : ∑ j, D j = s := legSeq_sum_eq hδ hsD_lo hsD_hi
  rw [isBipartiteGraphic_iff_zverovich_of_sum_eq (legSeq_antitone hγ hsC_lo hsC_hi)
    (hC_sum.trans hD_sum.symm)]
  intro k hk
  rw [Matrix.isDropIndex_iff] at hk
  have hα_le_k : legAlpha n γ₁ γ₂ s ≤ k := by
    rcases hk.2.2 with rfl | ⟨hkn, hlt⟩
    · exact legAlpha_le hγ hsC_hi
    · by_contra hkα
      have hk_lt_α : k < legAlpha n γ₁ γ₂ s := Nat.lt_of_not_ge hkα
      have h1 : C ⟨k, hkn⟩ = γ₁ := by simp [C, legSeq_apply, hk_lt_α]
      have h0 : C ⟨k - 1, by omega⟩ = γ₁ := by
        simp [C, legSeq_apply, show k - 1 < legAlpha n γ₁ γ₂ s by omega]
      change C ⟨k, hkn⟩ < C ⟨k - 1, _⟩ at hlt
      rw [h1, h0] at hlt
      exact lt_irrefl _ hlt
  have hDk : ∀ j : Fin m, D j ≤ k := fun j ↦
    (legSeq_bounds hδ hsD_lo hsD_hi j).2.trans (hα.trans hα_le_k)
  have hmin_eq : ∑ j : Fin m, min (D j) k = ∑ j : Fin m, D j :=
    Finset.sum_congr rfl fun j _ ↦ min_eq_left (hDk j)
  rw [hmin_eq, hD_sum]
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hC_sum

/-- Automatic bipartite graphicality of `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` when
`legAlpha n γ₁ γ₂ s < δ₂` (requiring only `γ₁ ≤ m` and `δ₁ ≤ n` when `F = ∅`). -/
theorem isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hα : legAlpha n γ₁ γ₂ s < δ₂) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_hi : s ≤ n * γ₁ := hs_hi.trans (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_hi : s ≤ m * δ₁ := hs_hi.trans (min_le_right _ _)
  set C := legSeq n γ₁ γ₂ s
  set D := legSeq m δ₁ δ₂ s
  have hC_sum : ∑ i, C i = s := legSeq_sum_eq hγ hsC_lo hsC_hi
  have hD_sum : ∑ j, D j = s := legSeq_sum_eq hδ hsD_lo hsD_hi
  rw [isBipartiteGraphic_iff_zverovich_of_sum_eq (legSeq_antitone hγ hsC_lo hsC_hi)
    (hC_sum.trans hD_sum.symm)]
  intro k hk
  rw [Matrix.isDropIndex_iff] at hk
  rcases hk.2.2 with rfl | ⟨hkn, hlt⟩
  · have hmin_eq : ∑ j : Fin m, min (D j) k = ∑ j : Fin m, D j :=
      Finset.sum_congr rfl fun j _ ↦ min_eq_left ((legSeq_bounds hδ hsD_lo hsD_hi j).2.trans hδ₁)
    rw [hmin_eq, hD_sum]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hC_sum
  · have hk_le_α1 : k ≤ legAlpha n γ₁ γ₂ s + 1 := by
      by_contra hk_gt
      have h1 : C ⟨k, hkn⟩ = γ₂ := by
        simp [C, legSeq_apply, show ¬ k < legAlpha n γ₁ γ₂ s by omega,
          show k ≠ legAlpha n γ₁ γ₂ s by omega]
      have h0 : C ⟨k - 1, by omega⟩ = γ₂ := by
        simp [C, legSeq_apply, show ¬ k - 1 < legAlpha n γ₁ γ₂ s by omega,
          show k - 1 ≠ legAlpha n γ₁ γ₂ s by omega]
      change C ⟨k, hkn⟩ < C ⟨k - 1, _⟩ at hlt
      rw [h1, h0] at hlt
      exact lt_irrefl _ hlt
    have hk_le_D : ∀ j : Fin m, k ≤ D j := fun j ↦
      hk_le_α1.trans ((Nat.succ_le_of_lt hα).trans (legSeq_bounds hδ hsD_lo hsD_hi j).1)
    have hmin_eq : ∑ j : Fin m, min (D j) k = m * k := by
      have hconst : ∑ j : Fin m, min (D j) k = ∑ _j : Fin m, k :=
        Finset.sum_congr rfl fun j _ ↦ min_eq_right (hk_le_D j)
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_fin]
    have hLHS_le : (∑ i : Fin n with i.1 < k, C i) ≤ k * γ₁ := by
      calc (∑ i : Fin n with i.1 < k, C i)
          ≤ ∑ _i ∈ univ.filter (fun i : Fin n ↦ i.1 < k), γ₁ :=
            Finset.sum_le_sum fun i _ ↦ (legSeq_bounds hγ hsC_lo hsC_hi i).2
        _ = k * γ₁ := by rw [Finset.sum_const, smul_eq_mul, card_filter_lt_eq hkn.le]
    rw [hmin_eq]
    exact hLHS_le.trans ((Nat.mul_le_mul_left k hγ₁).trans_eq (Nat.mul_comm k m))

/-- Automatic bipartite graphicality of `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` when
`γ₁ ≤ legAlpha m δ₁ δ₂ s`. -/
theorem isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hδ : δ₂ < δ₁)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hβ : γ₁ ≤ legAlpha m δ₁ δ₂ s) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  rw [← isBipartiteGraphic_comm]
  exact isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hδ hγ
    (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi) hβ

/-- Automatic bipartite graphicality of `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` when
`legAlpha m δ₁ δ₂ s < γ₂`. -/
theorem isBipartiteGraphic_legSeq_of_legBeta_lt_gamma₂ {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s ≤ min (n * γ₁) (m * δ₁))
    (hβ : legAlpha m δ₁ δ₂ s < γ₂) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  rw [← isBipartiteGraphic_comm]
  exact isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ hδ hδ₁ hγ hγ₁
    (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi) hβ

/-- **Zverovich--Zverovich characterization for the bipartite `LEG` pair**: for `s < min (n * γ₁)
(m * δ₁)`, `(legSeq n γ₁ γ₂ s, legSeq m δ₁ δ₂ s)` is bipartite graphic if and only if the two
inequalities at `k = α` and `k = α + 1` hold. -/
theorem isBipartiteGraphic_legSeq_iff {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁)) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) ↔
      (legAlpha n γ₁ γ₂ s : ℤ) * γ₁ ≤
          (legAlpha m δ₁ δ₂ s : ℤ) * min (legAlpha n γ₁ γ₂ s : ℤ) δ₁ +
            min (legAlpha n γ₁ γ₂ s : ℤ) (legGamma m δ₁ δ₂ s) +
            (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s - 1) ∧
        (legAlpha n γ₁ γ₂ s : ℤ) * γ₁ + legGamma n γ₁ γ₂ s ≤
          (legAlpha m δ₁ δ₂ s : ℤ) * min ((legAlpha n γ₁ γ₂ s : ℤ) + 1) δ₁ +
            min ((legAlpha n γ₁ γ₂ s : ℤ) + 1) (legGamma m δ₁ δ₂ s) +
            (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s - 1) := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_lt : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  set α := legAlpha n γ₁ γ₂ s
  set γ := legGamma n γ₁ γ₂ s
  set β := legAlpha m δ₁ δ₂ s
  set δ := legGamma m δ₁ δ₂ s
  have hα_lt : α < n := legAlpha_lt hγ hsC_lo hsC_lt
  have hβ_lt : β < m := legAlpha_lt hδ hsD_lo hsD_lt
  obtain ⟨hγ_lo, hγ_lt⟩ := legGamma_bounds_of_lt hγ hsC_lo hsC_lt
  obtain ⟨hδ_lo, _hδ_lt⟩ := legGamma_bounds_of_lt hδ hsD_lo hsD_lt
  by_cases hα_δ₂ : α < δ₂
  · have hbg : IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) :=
      isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁ hs_lo hs_hi.le hα_δ₂
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ hbg⟩
    · have hmin1 : min (α : ℤ) (δ₁ : ℤ) = α := min_eq_left (by omega)
      have hmin2 : min (α : ℤ) (δ : ℤ) = α := min_eq_left (by omega)
      rw [hmin1, hmin2]
      nlinarith
    · have hmin1 : min ((α : ℤ) + 1) (δ₁ : ℤ) = (α : ℤ) + 1 := min_eq_left (by omega)
      have hmin2 : min ((α : ℤ) + 1) (δ : ℤ) = (α : ℤ) + 1 := min_eq_left (by omega)
      rw [hmin1, hmin2]
      nlinarith
  · have hδ₂_le : δ₂ ≤ α := Nat.not_lt.mp hα_δ₂
    have hRHS_eq : ∀ k : ℕ, δ₂ ≤ k →
        ((∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k : ℕ) : ℤ) =
          (β : ℤ) * min (k : ℤ) δ₁ + min (k : ℤ) δ + (δ₂ : ℤ) * ((m : ℤ) - β - 1) := by
      intro k hk
      rw [sum_min_legSeq_eq hδ hsD_lo hsD_lt k, min_eq_right hk]
      have hsub : ((m - 1 - β : ℕ) : ℤ) = (m : ℤ) - β - 1 := by omega
      push_cast
      rw [hsub]
      ring
    have hC_sum : ∑ i, legSeq n γ₁ γ₂ s i = s := legSeq_sum_eq hγ hsC_lo hsC_lt.le
    have hD_sum : ∑ j, legSeq m δ₁ δ₂ s j = s := legSeq_sum_eq hδ hsD_lo hsD_lt.le
    constructor
    · intro hbg
      have hgr := (isBipartiteGraphic_iff_galeRyser_of_sum_eq
        (legSeq_antitone hγ hsC_lo hsC_lt.le) (hC_sum.trans hD_sum.symm)).mp hbg
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos α with hα0 | hα_pos
        · rw [hα0]
          push_cast
          have h1 : (0 : ℤ) ≤ min (0 : ℤ) (δ₁ : ℤ) := le_min le_rfl (by positivity)
          have h2 : (0 : ℤ) ≤ min (0 : ℤ) (δ : ℤ) := le_min le_rfl (by positivity)
          nlinarith
        · have hle : α * γ₁ ≤ ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) α := by
            rw [← prefixSum_legSeq_alpha hγ hsC_lo hsC_lt]
            exact hgr α hα_pos hα_lt.le
          have hleZ : ((α * γ₁ : ℕ) : ℤ) ≤
              ((∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) α : ℕ) : ℤ) :=
            Nat.cast_le.mpr hle
          rw [hRHS_eq α hδ₂_le] at hleZ
          simpa using hleZ
      · have hle : α * γ₁ + γ ≤ ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (α + 1) := by
          rw [← prefixSum_legSeq_alpha_succ hγ hsC_lo hsC_lt]
          exact hgr (α + 1) (by omega) (by omega)
        have hleZ : ((α * γ₁ + γ : ℕ) : ℤ) ≤
            ((∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) (α + 1) : ℕ) : ℤ) :=
          Nat.cast_le.mpr hle
        rw [hRHS_eq (α + 1) (by omega)] at hleZ
        simpa using hleZ
    · rintro ⟨h1, h2⟩
      rw [isBipartiteGraphic_iff_zverovich_of_sum_eq
        (legSeq_antitone hγ hsC_lo hsC_lt.le) (hC_sum.trans hD_sum.symm)]
      intro k hk
      rcases dropIndex_legSeq_cases hk with rfl | ⟨_hα1, rfl⟩ | rfl
      · have hmin_eq : ∑ j : Fin m, min (legSeq m δ₁ δ₂ s j) k =
            ∑ j : Fin m, legSeq m δ₁ δ₂ s j :=
          Finset.sum_congr rfl fun j _ ↦
            min_eq_left ((legSeq_bounds hδ hsD_lo hsD_lt.le j).2.trans hδ₁)
        rw [hmin_eq, hD_sum]
        exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq hC_sum
      · rw [prefixSum_legSeq_alpha hγ hsC_lo hsC_lt]
        exact Nat.cast_le (α := ℤ).mp (by rw [hRHS_eq α hδ₂_le]; simpa using h1)
      · rw [prefixSum_legSeq_alpha_succ hγ hsC_lo hsC_lt]
        exact Nat.cast_le (α := ℤ).mp (by rw [hRHS_eq (α + 1) (by omega)]; simpa using h2)

end BipartiteLEGCharacterization

/-! ### 2. `LEG` Parameter Conditions for Basic Bipartite Regions (`lem:alpha+1`) -/

section LemmaAlphaPlusOne

private lemma isBipartiteGraphic_legSeq_of_strong2 {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hstrong : ((legAlpha n γ₁ γ₂ s : ℤ) + 1) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s) ≤
      (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) :
    IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := by
  set α := legAlpha n γ₁ γ₂ s
  set γ := legGamma n γ₁ γ₂ s
  set β := legAlpha m δ₁ δ₂ s
  set δ := legGamma m δ₁ δ₂ s
  by_cases hα_ge : δ₁ ≤ α
  · exact isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hγ hδ hs_lo hs_hi.le hα_ge
  · by_cases hα_lt : α < δ₂
    · exact isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁ hs_lo hs_hi.le hα_lt
    · by_cases hβ_ge : γ₁ ≤ β
      · exact isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta hγ hδ hs_lo hs_hi.le hβ_ge
      · have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
        have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
        have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
        have hsD_lt : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
        obtain ⟨_hγ_lo, hγ_lt⟩ := legGamma_bounds_of_lt hγ hsC_lo hsC_lt
        obtain ⟨hδ_lo, _hδ_lt⟩ := legGamma_bounds_of_lt hδ hsD_lo hsD_lt
        rw [isBipartiteGraphic_legSeq_iff hγ hγ₁ hδ hδ₁ hs_lo hs_hi]
        have hmin_α_δ₁ : min (α : ℤ) (δ₁ : ℤ) = α := min_eq_left (by omega)
        have hmin_α1_δ₁ : min ((α : ℤ) + 1) (δ₁ : ℤ) = (α : ℤ) + 1 := min_eq_left (by omega)
        have hmin_α_δ : (δ₂ : ℤ) ≤ min (α : ℤ) (δ : ℤ) := le_min (by omega) (by omega)
        have hmin_α1_δ : (δ₂ : ℤ) ≤ min ((α : ℤ) + 1) (δ : ℤ) := le_min (by omega) (by omega)
        rw [hmin_α_δ₁, hmin_α1_δ₁]
        refine ⟨?_, ?_⟩
        · nlinarith
        · nlinarith

/-- **Bipartite `LEG` parameter sufficiency (main disjunction)**: if either `(α + 1)(γ₁ - β) ≤
δ₂(m - β)` or `(β + 1)(δ₁ - α) ≤ γ₂(n - α)`, then `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is
fully bipartite graphic. -/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (h : ((legAlpha n γ₁ γ₂ s : ℤ) + 1) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s) ≤
        (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s) ∨
      ((legAlpha m δ₁ δ₂ s : ℤ) + 1) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s) ≤
        (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  rw [isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le]
  rcases h with h1 | h2
  · exact isBipartiteGraphic_legSeq_of_strong2 hγ hγ₁ hδ hδ₁ hs_lo hs_hi h1
  · rw [← isBipartiteGraphic_comm]
    exact isBipartiteGraphic_legSeq_of_strong2 hδ hδ₁ hγ hγ₁
      (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi) h2

/-- **Bipartite `LEG` parameter sufficiency (boundary sharpening at `α = δ₁ - 1`)**: when `α = δ₁
- 1`, the weaker inequality `α(γ₁ - β) ≤ δ₂(m - β)` already implies full bipartite graphicality.
-/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha_eq_pred {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hα_eq : (legAlpha n γ₁ γ₂ s : ℤ) = (δ₁ : ℤ) - 1)
    (hle : (legAlpha n γ₁ γ₂ s : ℤ) * ((γ₁ : ℤ) - legAlpha m δ₁ δ₂ s) ≤
      (δ₂ : ℤ) * ((m : ℤ) - legAlpha m δ₁ δ₂ s)) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  rw [isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le]
  set α := legAlpha n γ₁ γ₂ s
  set γ := legGamma n γ₁ γ₂ s
  set β := legAlpha m δ₁ δ₂ s
  set δ := legGamma m δ₁ δ₂ s
  by_cases hα_lt : α < δ₂
  · exact isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁ hs_lo hs_hi.le hα_lt
  · have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
    have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
    have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
    have hsD_lt : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
    obtain ⟨hδ_lo, hδ_lt⟩ := legGamma_bounds_of_lt hδ hsD_lo hsD_lt
    have hα_lt_n : α < n := legAlpha_lt hγ hsC_lo hsC_lt
    have hsumC := legSeq_sum_int_eq hγ hsC_lo hsC_lt
    have hsumD := legSeq_sum_int_eq hδ hsD_lo hsD_lt
    rw [isBipartiteGraphic_legSeq_iff hγ hγ₁ hδ hδ₁ hs_lo hs_hi]
    have hmin_α_δ₁ : min (α : ℤ) (δ₁ : ℤ) = α := min_eq_left (by omega)
    have hmin_α_δ : (δ₂ : ℤ) ≤ min (α : ℤ) (δ : ℤ) := le_min (by omega) (by omega)
    have hmin_α1_δ₁ : min ((α : ℤ) + 1) (δ₁ : ℤ) = δ₁ := by rw [hα_eq]; simp
    have hmin_α1_δ : min ((α : ℤ) + 1) (δ : ℤ) = δ := min_eq_right (by omega)
    rw [hmin_α_δ₁, hmin_α1_δ₁, hmin_α1_δ]
    refine ⟨by linarith, ?_⟩
    have hRHS_s : (β : ℤ) * δ₁ + δ + (δ₂ : ℤ) * ((m : ℤ) - β - 1) = (s : ℤ) := by
      linarith [hsumD]
    have hnonneg : 0 ≤ ((n : ℤ) - 1 - α) * γ₂ := mul_nonneg (by omega) (by positivity)
    linarith [hsumC]

/-- **Bipartite `LEG` parameter sufficiency (boundary sharpening at `β = γ₁ - 1`)**: when `β = γ₁
- 1`, the weaker inequality `β(δ₁ - α) ≤ γ₂(n - α)` already implies full bipartite graphicality.
-/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_of_legBeta_eq_pred {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hβ_eq : (legAlpha m δ₁ δ₂ s : ℤ) = (γ₁ : ℤ) - 1)
    (hle : (legAlpha m δ₁ δ₂ s : ℤ) * ((δ₁ : ℤ) - legAlpha n γ₁ γ₂ s) ≤
      (γ₂ : ℤ) * ((n : ℤ) - legAlpha n γ₁ γ₂ s)) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  rw [isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le,
    ← isBipartiteGraphic_comm]
  exact (isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hδ hγ
    (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi.le)).mp
      (isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha_eq_pred hδ hδ₁ hγ hγ₁
        (by simpa [max_comm] using hs_lo) (by simpa [min_comm] using hs_hi) hβ_eq hle)

end LemmaAlphaPlusOne

/-! ### 3. Very Simple Bipartite Regions Extending `(PS1)` (`th:b-fully1`) -/

section TheoremBFully1

private lemma not_isBipartiteGraphic_legSeq_alpha_eq_delta₂_absurd {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hs_lo : max (n * γ₂) (m * δ₂) ≤ s) (hs_hi : s < min (n * γ₁) (m * δ₁))
    (hPB : ((γ₁ : ℤ) - γ₂ - 1) * ((δ₁ : ℤ) - δ₂ - 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) + (δ₂ : ℤ) * ((m : ℤ) - γ₁) - 3)
    (hα_eq : legAlpha n γ₁ γ₂ s = δ₂)
    (hnot : ¬ IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s)) : False := by
  have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
  have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
  have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
  have hsD_lt : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
  set γ := legGamma n γ₁ γ₂ s
  set β := legAlpha m δ₁ δ₂ s
  set δ := legGamma m δ₁ δ₂ s
  obtain ⟨_hγ_lo, hγ_lt⟩ := legGamma_bounds_of_lt hγ hsC_lo hsC_lt
  obtain ⟨hδ_lo, hδ_lt⟩ := legGamma_bounds_of_lt hδ hsD_lo hsD_lt
  have hsumC := legSeq_sum_int_eq hγ hsC_lo hsC_lt
  have hsumD := legSeq_sum_int_eq hδ hsD_lo hsD_lt
  rw [hα_eq] at hsumC
  rw [isBipartiteGraphic_legSeq_iff hγ hγ₁ hδ hδ₁ hs_lo hs_hi, hα_eq] at hnot
  have h1_holds : (δ₂ : ℤ) * γ₁ ≤
      (β : ℤ) * min (δ₂ : ℤ) δ₁ + min (δ₂ : ℤ) δ + (δ₂ : ℤ) * ((m : ℤ) - β - 1) := by
    rw [min_eq_left (by omega), min_eq_left (by omega)]
    nlinarith
  have h2_fails : (β : ℤ) * min ((δ₂ : ℤ) + 1) δ₁ + min ((δ₂ : ℤ) + 1) δ +
      (δ₂ : ℤ) * ((m : ℤ) - β - 1) + 1 ≤ (δ₂ : ℤ) * γ₁ + γ := by
    push Not at hnot
    exact Int.add_one_le_iff.mpr (hnot h1_holds)
  have hmin1 : min ((δ₂ : ℤ) + 1) (δ₁ : ℤ) = (δ₂ : ℤ) + 1 := min_eq_left (by omega)
  set μ : ℤ := min 1 ((δ : ℤ) - δ₂)
  have hμ_eq : min ((δ₂ : ℤ) + 1) (δ : ℤ) = (δ₂ : ℤ) + μ := by
    dsimp [μ]; omega
  rw [hmin1, hμ_eq] at h2_fails
  have hμ_nonneg : 0 ≤ μ := le_min (by omega) (by omega)
  set b : ℤ := (δ₁ : ℤ) - δ₂
  set c : ℤ := (β : ℤ) - γ₂
  set d : ℤ := (γ₁ : ℤ) - β
  set A_area : ℤ := (δ₂ : ℤ) * ((m : ℤ) - γ₁)
  set D_area : ℤ := (γ₂ : ℤ) * ((n : ℤ) - δ₁)
  have hA_nonneg : 0 ≤ A_area := mul_nonneg (by positivity) (by omega)
  have hD_nonneg : 0 ≤ D_area := mul_nonneg (by positivity) (by omega)
  have hgap : (β : ℤ) + μ + 1 ≤ (δ₂ : ℤ) * γ₁ + γ - (m : ℤ) * δ₂ := by linarith
  have hd_ge : A_area + 2 ≤ d := by
    have hγ_le : (γ : ℤ) ≤ (β : ℤ) + d - 1 := by dsimp [d]; omega
    have hident : A_area + (δ₂ : ℤ) * γ₁ = (m : ℤ) * δ₂ := by dsimp [A_area]; ring
    linarith [hgap, hγ_le, hident, hμ_nonneg]
  have hsum_rel : ((δ₂ : ℤ) * γ₁ + γ - (m : ℤ) * δ₂) + D_area + (b - 1) * γ₂ =
      (β : ℤ) * b + ((δ : ℤ) - δ₂) := by
    dsimp [D_area, b]
    linarith [hsumC, hsumD]
  have hkey : D_area + (b - 1) * γ₂ + 1 ≤ (β : ℤ) * (b - 1) + ((δ : ℤ) - δ₂ - μ) := by
    linarith
  by_cases hb1 : b = 1
  · have hδ_eq : (δ : ℤ) = δ₂ := by dsimp [b] at hb1; omega
    have hμ0 : μ = 0 := by dsimp [μ]; rw [hδ_eq]; simp
    rw [hb1, hδ_eq, hμ0] at hkey
    linarith [hD_nonneg, hkey]
  · have hb2 : 2 ≤ b := by dsimp [b] at hb1 ⊢; omega
    have hrem_le : (δ : ℤ) - δ₂ - μ ≤ b - 2 := by
      dsimp [μ, b]
      omega
    have hbc : D_area + 3 ≤ b * c + b - c := by
      have hβc : (β : ℤ) * (b - 1) = c * (b - 1) + (b - 1) * γ₂ := by dsimp [c]; ring
      have hbc_id : c * (b - 1) + (b - 2) = b * c + b - c - 2 := by ring
      linarith [hkey, hrem_le, hβc, hbc_id]
    have hPB' : (b - 1) * (c + d - 1) ≤ A_area + D_area - 3 := by
      have hcd : (γ₁ : ℤ) - γ₂ - 1 = c + d - 1 := by dsimp [c, d]; ring
      have hbd : (δ₁ : ℤ) - δ₂ - 1 = b - 1 := by dsimp [b]
      rw [hcd, hbd] at hPB
      linarith
    have hid : (b - 2) * (d - 2) + 5 =
        (b - 1) * (c + d - 1) + 8 - (b * c + b - c) - d := by ring
    have hnonneg_prod : 0 ≤ (b - 2) * (d - 2) :=
      mul_nonneg (by linarith [hb2]) (by linarith [hA_nonneg, hd_ge])
    linarith [hd_ge, hbc, hPB', hid, hnonneg_prod]

/-- **Area-sum criterion for very simple bipartite regions**: the very simple bipartite
region `verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic whenever
`(γ₁ - γ₂ - 1)(δ₁ - δ₂ - 1) ≤ γ₂(n - δ₁) + δ₂(m - γ₁) - 3`. -/
theorem isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hPB : ((γ₁ : ℤ) - γ₂ - 1) * ((δ₁ : ℤ) - δ₂ - 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) + (δ₂ : ℤ) * ((m : ℤ) - γ₁) - 3) :
    IsFullyBipartiteGraphic (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) := by
  intro p hp
  rw [mem_verySimpleBipartiteRegion_iff] at hp
  rcases hp with ⟨s, ⟨hs_lo, hs_hi⟩, hp_s⟩
  suffices hfull : IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) from
    hfull p hp_s
  by_contra hnot_full
  have hnot_leg : ¬ IsBipartiteGraphic (legSeq n γ₁ γ₂ s) (legSeq m δ₁ δ₂ s) := fun hleg ↦
    hnot_full ((isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ
      hs_lo.le hs_hi.le).mpr hleg)
  set α := legAlpha n γ₁ γ₂ s
  set β := legAlpha m δ₁ δ₂ s
  have hα_ge : δ₂ ≤ α := by
    by_contra hlt
    exact hnot_leg (isBipartiteGraphic_legSeq_of_legAlpha_lt_delta₂ hγ hγ₁ hδ hδ₁
      hs_lo.le hs_hi.le (Nat.lt_of_not_ge hlt))
  have hα_lt : α < δ₁ := by
    by_contra hge
    exact hnot_leg (isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hγ hδ
      hs_lo.le hs_hi.le (Nat.not_lt.mp hge))
  have hβ_ge : γ₂ ≤ β := by
    by_contra hlt
    exact hnot_leg (isBipartiteGraphic_legSeq_of_legBeta_lt_gamma₂ hγ hγ₁ hδ hδ₁
      hs_lo.le hs_hi.le (Nat.lt_of_not_ge hlt))
  have hβ_lt : β < γ₁ := by
    by_contra hge
    exact hnot_leg (isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta hγ hδ
      hs_lo.le hs_hi.le (Nat.not_lt.mp hge))
  rcases eq_or_lt_of_le hα_ge with hα_eq | hα_gt
  · exact not_isBipartiteGraphic_legSeq_alpha_eq_delta₂_absurd hγ hγ₁ hδ hδ₁
      hs_lo.le hs_hi hPB hα_eq.symm hnot_leg
  · rcases eq_or_lt_of_le hβ_ge with hβ_eq | hβ_gt
    · have hnot_symm : ¬ IsBipartiteGraphic (legSeq m δ₁ δ₂ s) (legSeq n γ₁ γ₂ s) :=
        fun h ↦ hnot_leg h.symm
      exact not_isBipartiteGraphic_legSeq_alpha_eq_delta₂_absurd hδ hδ₁ hγ hγ₁
        (by simpa [max_comm] using hs_lo.le) (by simpa [min_comm] using hs_hi)
        (by linarith) hβ_eq.symm hnot_symm
    · have hfail1 : (δ₂ : ℤ) * ((m : ℤ) - β) + 1 ≤ ((α : ℤ) + 1) * ((γ₁ : ℤ) - β) := by
        by_contra hle
        exact hnot_full (isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha
          hγ hγ₁ hδ hδ₁ hs_lo.le hs_hi (Or.inl (Int.lt_add_one_iff.mp (not_le.mp hle))))
      have hfail2 : (γ₂ : ℤ) * ((n : ℤ) - α) + 1 ≤ ((β : ℤ) + 1) * ((δ₁ : ℤ) - α) := by
        by_contra hle
        exact hnot_full (isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha
          hγ hγ₁ hδ hδ₁ hs_lo.le hs_hi (Or.inr (Int.lt_add_one_iff.mp (not_le.mp hle))))
      set a : ℤ := (α : ℤ) - δ₂
      set b : ℤ := (δ₁ : ℤ) - α
      set c : ℤ := (β : ℤ) - γ₂
      set d : ℤ := (γ₁ : ℤ) - β
      set A_area : ℤ := (δ₂ : ℤ) * ((m : ℤ) - γ₁)
      set D_area : ℤ := (γ₂ : ℤ) * ((n : ℤ) - δ₁)
      have ha1 : 1 ≤ a := by dsimp [a]; omega
      have hc1 : 1 ≤ c := by dsimp [c]; omega
      have hprod_ac : 0 ≤ (a - 1) * (c - 1) := mul_nonneg (by linarith [ha1]) (by linarith [hc1])
      have hPB_abcd : (a + b - 1) * (c + d - 1) ≤ A_area + D_area - 3 := by
        have h1 : (γ₁ : ℤ) - γ₂ - 1 = c + d - 1 := by dsimp [c, d]; ring
        have h2 : (δ₁ : ℤ) - δ₂ - 1 = a + b - 1 := by dsimp [a, b]; ring
        rw [h1, h2] at hPB
        linarith
      have hmust1 : A_area + 1 ≤ a * d + d := by
        have h1 : ((α : ℤ) + 1) * ((γ₁ : ℤ) - β) - (δ₂ : ℤ) * ((m : ℤ) - β) =
            a * d + d - A_area := by dsimp [A_area, a, d]; ring
        linarith [hfail1, h1]
      have hmust2 : D_area + 1 ≤ b * c + b := by
        have h2 : ((β : ℤ) + 1) * ((δ₁ : ℤ) - α) - (γ₂ : ℤ) * ((n : ℤ) - α) =
            b * c + b - D_area := by dsimp [D_area, b, c]; ring
        linarith [hfail2, h2]
      by_cases hb_eq : b = 1
      · have hα_pred : (α : ℤ) = (δ₁ : ℤ) - 1 := by dsimp [b] at hb_eq; omega
        have hstrong_a : A_area + 1 ≤ a * d := by
          have hfail_a : (δ₂ : ℤ) * ((m : ℤ) - β) + 1 ≤ (α : ℤ) * ((γ₁ : ℤ) - β) := by
            by_contra hle
            exact hnot_full (isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha_eq_pred
              hγ hγ₁ hδ hδ₁ hs_lo.le hs_hi hα_pred (Int.lt_add_one_iff.mp (not_le.mp hle)))
          have h1 : (α : ℤ) * ((γ₁ : ℤ) - β) - (δ₂ : ℤ) * ((m : ℤ) - β) =
              a * d - A_area := by dsimp [A_area, a, d]; ring
          linarith [hfail_a, h1]
        rw [hb_eq] at hPB_abcd hmust2
        have hid : (a - 1) * (c - 1) + 3 =
            (a + 1 - 1) * (c + d - 1) + 5 - a * d - (1 * c + 1) := by ring
        linarith [hPB_abcd, hstrong_a, hmust2, hprod_ac, hid]
      · by_cases hd_eq : d = 1
        · have hβ_pred : (β : ℤ) = (γ₁ : ℤ) - 1 := by dsimp [d] at hd_eq; omega
          have hstrong_b : D_area + 1 ≤ b * c := by
            have hfail_b : (γ₂ : ℤ) * ((n : ℤ) - α) + 1 ≤ (β : ℤ) * ((δ₁ : ℤ) - α) := by
              by_contra hle
              exact hnot_full (isFullyBipartiteGraphic_basicBipartiteRegion_of_legBeta_eq_pred
                hγ hγ₁ hδ hδ₁ hs_lo.le hs_hi hβ_pred (Int.lt_add_one_iff.mp (not_le.mp hle)))
            have h2 : (β : ℤ) * ((δ₁ : ℤ) - α) - (γ₂ : ℤ) * ((n : ℤ) - α) =
                b * c - D_area := by dsimp [D_area, b, c]; ring
            linarith [hfail_b, h2]
          rw [hd_eq] at hPB_abcd hmust1
          have hid : (a - 1) * (c - 1) + 3 =
              (a + b - 1) * (c + 1 - 1) + 5 - (a * 1 + 1) - b * c := by ring
          linarith [hPB_abcd, hmust1, hstrong_b, hprod_ac, hid]
        · have hb2 : 2 ≤ b := by dsimp [b] at hb_eq ⊢; omega
          have hd2 : 2 ≤ d := by dsimp [d] at hd_eq ⊢; omega
          have hprod_bd : 0 ≤ (b - 2) * (d - 2) :=
            mul_nonneg (by linarith [hb2]) (by linarith [hd2])
          have hid : (a - 1) * (c - 1) + (b - 2) * (d - 2) + 1 =
              (a + b - 1) * (c + d - 1) + 5 - (a * d + d) - (b * c + b) := by ring
          linarith [hPB_abcd, hmust1, hmust2, hprod_ac, hprod_bd, hid]

end TheoremBFully1

/-! ### 4. Degree-Sum Lower-Bound Regions Extending `(PS2)` (`th:fully2`) -/

section TheoremFully2

private lemma isFullyBipartiteGraphic_basicBipartiteRegion_of_not_strict_hi
    {s n γ₁ γ₂ m δ₁ δ₂ : ℕ} (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (h : ¬ (max (n * γ₂) (m * δ₂) ≤ s ∧ s < min (n * γ₁) (m * δ₁))) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  by_cases hmem : max (n * γ₂) (m * δ₂) ≤ s ∧ s ≤ min (n * γ₁) (m * δ₁)
  · have hs_eq : s = min (n * γ₁) (m * δ₁) := by omega
    rw [isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hmem.1 hmem.2]
    rcases min_choice (n * γ₁) (m * δ₁) with hmin | hmin
    · have hs_n : s = n * γ₁ := hs_eq.trans hmin
      refine isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hγ hδ hmem.1 hmem.2 ?_
      rw [hs_n, legAlpha_eq_of_sum_eq hγ]
      exact hδ₁
    · have hs_m : s = m * δ₁ := hs_eq.trans hmin
      refine isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta hγ hδ hmem.1 hmem.2 ?_
      rw [hs_m, legAlpha_eq_of_sum_eq hδ]
      exact hγ₁
  · intro p hp
    exact (hmem (basicBipartiteRegion_nonempty_imp_bounds ⟨p, hp⟩)).elim

/-- **Degree-sum product criterion (basic-region form)**: if
`(γ₁ + 1) * (δ₁ + 1) ≤ s`, then `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is fully bipartite
graphic. -/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hφ : (γ₁ + 1) * (δ₁ + 1) ≤ s) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  by_cases hs : max (n * γ₂) (m * δ₂) ≤ s ∧ s < min (n * γ₁) (m * δ₁)
  · rcases hs with ⟨hs_lo, hs_hi⟩
    set α := legAlpha n γ₁ γ₂ s
    set γ := legGamma n γ₁ γ₂ s
    set β := legAlpha m δ₁ δ₂ s
    by_cases hα_ge : δ₁ ≤ α
    · exact (isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le).mpr
        (isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hγ hδ hs_lo hs_hi.le hα_ge)
    · by_cases hβ_ge : γ₁ ≤ β
      · exact (isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le).mpr
          (isBipartiteGraphic_legSeq_of_gamma₁_le_legBeta hγ hδ hs_lo hs_hi.le hβ_ge)
      · refine isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha hγ hγ₁ hδ hδ₁
          hs_lo hs_hi (Or.inr ?_)
        have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
        have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
        obtain ⟨_hγ_lo, hγ_lt⟩ := legGamma_bounds_of_lt hγ hsC_lo hsC_lt
        have hsumC := legSeq_sum_int_eq hγ hsC_lo hsC_lt
        have hφZ : ((γ₁ : ℤ) + 1) * ((δ₁ : ℤ) + 1) ≤ (s : ℤ) := by exact_mod_cast hφ
        nlinarith
  · exact isFullyBipartiteGraphic_basicBipartiteRegion_of_not_strict_hi hγ hγ₁ hδ hδ₁ hs

/-- **Degree-sum product criterion (simple-region union form)**: the simple region `𝔅[φ_{2'}]`
uniting all basic regions with `(γ₁ + 1) * (δ₁ + 1) ≤ s` is fully bipartite graphic. -/
theorem isFullyBipartiteGraphic_iUnion_of_mul_le_sum {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n) :
    IsFullyBipartiteGraphic
      (⋃ (s : ℕ) (_ : (γ₁ + 1) * (δ₁ + 1) ≤ s), basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  intro p hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  rcases hp with ⟨s, hφ, hp_s⟩
  exact isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum hγ hγ₁ hδ hδ₁ hφ p hp_s

end TheoremFully2

/-! ### 5. Quadratic Degree-Sum Condition and Discriminant Criterion (`th:fully5`,
`cor:verysimple_fg`) -/

section QuadraticAndDiscriminant

/-- **Quadratic criterion for basic bipartite regions**: the basic bipartite
region `basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic whenever
`(s - m * δ₂ - (γ₂ - 1)(δ₁ - δ₂))(n * γ₁ - s - (n - δ₁ - 1)(γ₁ - γ₂)) ≤`
`γ₂(n - δ₁)(δ₁ - δ₂)(γ₁ - γ₂)`. -/
theorem isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hquad : ((s : ℤ) - (m : ℤ) * δ₂ - ((γ₂ : ℤ) - 1) * ((δ₁ : ℤ) - δ₂)) *
        ((n : ℤ) * γ₁ - (s : ℤ) - ((n : ℤ) - δ₁ - 1) * ((γ₁ : ℤ) - γ₂)) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) * ((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂)) :
    IsFullyBipartiteGraphic (basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) := by
  by_cases hs : max (n * γ₂) (m * δ₂) ≤ s ∧ s < min (n * γ₁) (m * δ₁)
  · rcases hs with ⟨hs_lo, hs_hi⟩
    set α := legAlpha n γ₁ γ₂ s
    set γ := legGamma n γ₁ γ₂ s
    set β := legAlpha m δ₁ δ₂ s
    set δ := legGamma m δ₁ δ₂ s
    by_cases hβ_lt : β < γ₂
    · exact (isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le).mpr
        (isBipartiteGraphic_legSeq_of_legBeta_lt_gamma₂ hγ hγ₁ hδ hδ₁ hs_lo hs_hi.le hβ_lt)
    · by_cases hα_ge : δ₁ ≤ α
      · exact (isFullyBipartiteGraphic_basicBipartiteRegion_iff_leg hγ hδ hs_lo hs_hi.le).mpr
          (isBipartiteGraphic_legSeq_of_delta₁_le_legAlpha hγ hδ hs_lo hs_hi.le hα_ge)
      · refine isFullyBipartiteGraphic_basicBipartiteRegion_of_legAlpha hγ hγ₁ hδ hδ₁
          hs_lo hs_hi (Or.inr ?_)
        have hsC_lo : n * γ₂ ≤ s := (le_max_left _ _).trans hs_lo
        have hsC_lt : s < n * γ₁ := lt_of_lt_of_le hs_hi (min_le_left _ _)
        have hsD_lo : m * δ₂ ≤ s := (le_max_right _ _).trans hs_lo
        have hsD_lt : s < m * δ₁ := lt_of_lt_of_le hs_hi (min_le_right _ _)
        obtain ⟨_hγ_lo, hγ_lt⟩ := legGamma_bounds_of_lt hγ hsC_lo hsC_lt
        obtain ⟨hδ_lo, _hδ_lt⟩ := legGamma_bounds_of_lt hδ hsD_lo hsD_lt
        have hsumC := legSeq_sum_int_eq hγ hsC_lo hsC_lt
        have hsumD := legSeq_sum_int_eq hδ hsD_lo hsD_lt
        have hf1 : ((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - δ₂) ≤
            (s : ℤ) - (m : ℤ) * δ₂ - ((γ₂ : ℤ) - 1) * ((δ₁ : ℤ) - δ₂) := by
          linarith [hsumD]
        have hf2 : ((δ₁ : ℤ) - α) * ((γ₁ : ℤ) - γ₂) ≤
            (n : ℤ) * γ₁ - (s : ℤ) - ((n : ℤ) - δ₁ - 1) * ((γ₁ : ℤ) - γ₂) := by
          linarith [hsumC]
        have hf1_nonneg : 0 ≤ ((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - δ₂) :=
          mul_nonneg (by omega) (by omega)
        have hf2_nonneg : 0 ≤ ((δ₁ : ℤ) - α) * ((γ₁ : ℤ) - γ₂) :=
          mul_nonneg (by omega) (by omega)
        have hmul : (((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - δ₂)) *
            (((δ₁ : ℤ) - α) * ((γ₁ : ℤ) - γ₂)) ≤
            (γ₂ : ℤ) * ((n : ℤ) - δ₁) * ((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂) :=
          (mul_le_mul hf1 hf2 hf2_nonneg (hf1_nonneg.trans hf1)).trans hquad
        have hpos_xy : 0 < ((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂) :=
          mul_pos (by omega) (by omega)
        have hcancel : ((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - α) ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁) := by
          refine le_of_mul_le_mul_right ?_ hpos_xy
          calc (((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - α)) * (((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂))
              = (((β : ℤ) - γ₂ + 1) * ((δ₁ : ℤ) - δ₂)) *
                  (((δ₁ : ℤ) - α) * ((γ₁ : ℤ) - γ₂)) := by ring
            _ ≤ (γ₂ : ℤ) * ((n : ℤ) - δ₁) * ((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂) := hmul
            _ = ((γ₂ : ℤ) * ((n : ℤ) - δ₁)) * (((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂)) := by ring
        nlinarith
  · exact isFullyBipartiteGraphic_basicBipartiteRegion_of_not_strict_hi hγ hγ₁ hδ hδ₁ hs

/-- **Discriminant criterion for very simple bipartite regions**: when
`(δ₁ - δ₂) + (γ₁ - γ₂) ≤ δ₂ * (m - γ₁)` and `x * y = (δ₁ - δ₂)(γ₁ - γ₂)` lies between
`(√(A_area - x - y) - √D_area)²` and `(√(A_area - x - y) + √D_area)²` (where
`A_area = δ₂ * (m - γ₁)` and `D_area = γ₂ * (n - δ₁)`), the very simple bipartite region
`verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂` is fully bipartite graphic. -/
theorem isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hA : ((δ₁ : ℝ) - δ₂) + ((γ₁ : ℝ) - γ₂) ≤ (δ₂ : ℝ) * ((m : ℝ) - γ₁))
    (hlo : (Real.sqrt ((δ₂ : ℝ) * ((m : ℝ) - γ₁) - ((δ₁ : ℝ) - δ₂) - ((γ₁ : ℝ) - γ₂)) -
        Real.sqrt ((γ₂ : ℝ) * ((n : ℝ) - δ₁))) ^ 2 ≤ ((δ₁ : ℝ) - δ₂) * ((γ₁ : ℝ) - γ₂))
    (hhi : ((δ₁ : ℝ) - δ₂) * ((γ₁ : ℝ) - γ₂) ≤
      (Real.sqrt ((δ₂ : ℝ) * ((m : ℝ) - γ₁) - ((δ₁ : ℝ) - δ₂) - ((γ₁ : ℝ) - γ₂)) +
        Real.sqrt ((γ₂ : ℝ) * ((n : ℝ) - δ₁))) ^ 2) :
    IsFullyBipartiteGraphic (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) := by
  intro p hp
  rw [mem_verySimpleBipartiteRegion_iff] at hp
  rcases hp with ⟨s, _hs, hp_s⟩
  refine isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic hγ hγ₁ hδ hδ₁ ?_ p hp_s
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  set x : ℝ := (δ₁ : ℝ) - δ₂
  set y : ℝ := (γ₁ : ℝ) - γ₂
  set A_area : ℝ := (δ₂ : ℝ) * ((m : ℝ) - γ₁)
  set D_area : ℝ := (γ₂ : ℝ) * ((n : ℝ) - δ₁)
  set u : ℝ := Real.sqrt (A_area - x - y)
  set v : ℝ := Real.sqrt D_area
  set P : ℝ := x * y
  have hu2 : u ^ 2 = A_area - x - y := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = D_area :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hδ₁)))
  set A : ℝ := (m : ℝ) * δ₂ + ((γ₂ : ℝ) - 1) * x
  set B : ℝ := (n : ℝ) * γ₁ - ((n : ℝ) - δ₁ - 1) * y
  have hAB : A - B = (u ^ 2 - v ^ 2) - P := by
    rw [hu2, hv2]
    dsimp [A, B, A_area, D_area, x, y, P]
    ring
  have hdisc_ident : (A - B) ^ 2 - 4 * (D_area * P) = (P - (u - v) ^ 2) * (P - (u + v) ^ 2) := by
    rw [hAB, ← hv2]
    ring
  have hdisc_nonpos : (A - B) ^ 2 - 4 * (D_area * P) ≤ 0 := by
    rw [hdisc_ident]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  have hsq : 4 * (((s : ℝ) - A) * (B - (s : ℝ))) + (2 * (s : ℝ) - A - B) ^ 2 = (A - B) ^ 2 := by
    ring
  have hnonneg_sq : 0 ≤ (2 * (s : ℝ) - A - B) ^ 2 := sq_nonneg _
  have hLHS_eq : ((s : ℝ) - (m : ℝ) * δ₂ - ((γ₂ : ℝ) - 1) * x) *
      ((n : ℝ) * γ₁ - (s : ℝ) - ((n : ℝ) - δ₁ - 1) * y) =
      ((s : ℝ) - A) * (B - (s : ℝ)) := by dsimp [A, B]; ring
  have hRHS_eq : D_area * x * y = D_area * P := by dsimp [P]; ring
  rw [hLHS_eq, hRHS_eq]
  linarith

end QuadraticAndDiscriminant

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses and Strict Separation -/

section ConcreteWitnesses

/-- Concrete non-degenerate witness on `Fin 10 × Fin 10` (`γ₁ = δ₁ = 6`, `γ₂ = δ₂ = 2`):
`verySimpleBipartiteRegion 10 6 2 10 6 2` is nonempty, the `(PS1)` maximum condition fails
(`9 > max 8 8`), while the area-sum criterion (`9 ≤ 8 + 8 - 3 = 13`) certifies full bipartite
graphicality. -/
theorem area_sum_strictly_extends_ps1_witness :
    (legSeq 10 6 2 30, legSeq 10 6 2 30) ∈ verySimpleBipartiteRegion 10 6 2 10 6 2 ∧
      ¬ (((6 : ℤ) - 2 - 1) * ((6 : ℤ) - 2 - 1) ≤
          max ((2 : ℤ) * ((10 : ℤ) - 6)) ((2 : ℤ) * ((10 : ℤ) - 6))) ∧
      ((6 : ℤ) - 2 - 1) * ((6 : ℤ) - 2 - 1) ≤
        (2 : ℤ) * ((10 : ℤ) - 6) + (2 : ℤ) * ((10 : ℤ) - 6) - 3 ∧
      IsFullyBipartiteGraphic (verySimpleBipartiteRegion 10 6 2 10 6 2) := by
  refine ⟨?_, by decide, by decide,
    isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  rw [mem_verySimpleBipartiteRegion_iff]
  exact ⟨30, ⟨by decide, by decide⟩,
    legPair_mem_basicBipartiteRegion (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete non-degenerate witness on `Fin 18 × Fin 26` (`γ₁ = δ₁ = 10`, `γ₂ = δ₂ = 2`):
`verySimpleBipartiteRegion 18 10 2 26 10 2` is nonempty, the area-sum criterion fails
(`49 > 16 + 32 - 3 = 45`), while the discriminant criterion the discriminant criterion holds
(`(4 - 4)² = 0 ≤ 64 ≤ 64 = (4 + 4)²`) and certifies full bipartite graphicality. -/
theorem sqrt_bounds_strictly_extends_area_sum_witness :
    (legSeq 18 10 2 100, legSeq 26 10 2 100) ∈ verySimpleBipartiteRegion 18 10 2 26 10 2 ∧
      ¬ (((10 : ℤ) - 2 - 1) * ((10 : ℤ) - 2 - 1) ≤
          (2 : ℤ) * ((18 : ℤ) - 10) + (2 : ℤ) * ((26 : ℤ) - 10) - 3) ∧
      IsFullyBipartiteGraphic (verySimpleBipartiteRegion 18 10 2 26 10 2) := by
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by decide,
    isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num [hsqrt16]) (by norm_num [hsqrt16])⟩
  rw [mem_verySimpleBipartiteRegion_iff]
  exact ⟨100, ⟨by decide, by decide⟩,
    legPair_mem_basicBipartiteRegion (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete non-degenerate witness on `Fin 8 × Fin 8` (`s = 25`, `γ₁ = δ₁ = 4`, `γ₂ = δ₂ = 1`):
`basicBipartiteRegion 25 8 4 1 8 4 1` is nonempty, `(PS2)` (`2 * γ₁² ≤ s`, i.e. `32 ≤ 25`) fails,
while the product criterion (`(4 + 1) * (4 + 1) = 25 ≤ 25`) certifies full bipartite graphicality.
-/
theorem mul_le_sum_strictly_extends_ps2_witness :
    (legSeq 8 4 1 25, legSeq 8 4 1 25) ∈ basicBipartiteRegion 25 8 4 1 8 4 1 ∧
      max (8 * 1) (8 * 1) < 25 ∧ 25 < min (8 * 4) (8 * 4) ∧
      ¬ (2 * 4 ^ 2 ≤ 25) ∧
      (4 + 1) * (4 + 1) ≤ 25 ∧
      IsFullyBipartiteGraphic (basicBipartiteRegion 25 8 4 1 8 4 1) :=
  ⟨legPair_mem_basicBipartiteRegion (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide,
    isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Concrete non-degenerate witness on `Fin 8 × Fin 8` (`s = 24`, `γ₁ = δ₁ = 5`, `γ₂ = δ₂ = 2`):
`basicBipartiteRegion 24 8 5 2 8 5 2` is nonempty, the product criterion (`36 ≤ 24`) fails, while
the quadratic criterion (`5 * 10 = 50 ≤ 54`) certifies full bipartite graphicality. -/
theorem quadratic_basicBipartiteRegion_witness :
    (legSeq 8 5 2 24, legSeq 8 5 2 24) ∈ basicBipartiteRegion 24 8 5 2 8 5 2 ∧
      max (8 * 2) (8 * 2) < 24 ∧ 24 < min (8 * 5) (8 * 5) ∧
      ¬ ((5 + 1) * (5 + 1) ≤ 24) ∧
      IsFullyBipartiteGraphic (basicBipartiteRegion 24 8 5 2 8 5 2) :=
  ⟨legPair_mem_basicBipartiteRegion (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide,
    isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end ConcreteWitnesses

/-! ### 7. End-to-End `(n m)^5` Perturbation Bounds and `P`-Stability Corollaries -/

section BipartitePStabilityCorollaries

/-- End-to-end `(n * m)^5` perturbation bound for very simple bipartite regions satisfying the
area-sum inequality. -/
theorem bipartitePerturbationRatio_le_of_area_sum {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hPB : ((γ₁ : ℤ) - γ₂ - 1) * ((δ₁ : ℤ) - δ₂ - 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) + (δ₂ : ℤ) * ((m : ℤ) - γ₁) - 3)
    (hmem : (C, D) ∈ verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 :=
  bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_verySimpleBipartiteRegion
    (isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum hγ hγ₁ hδ hδ₁ hPB) hmem

/-- Concrete `(X : Polynomial ℝ) ^ 10` polynomial stability for very simple bipartite regions
satisfying the area-sum inequality. -/
theorem isPolyStableOn_verySimpleBipartiteRegion_of_area_sum {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hPB : ((γ₁ : ℤ) - γ₂ - 1) * ((δ₁ : ℤ) - δ₂ - 1) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) + (δ₂ : ℤ) * ((m : ℤ) - γ₁) - 3) :
    IsPolyStableOn (verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) ∅
      ((Polynomial.X : Polynomial ℝ) ^ 10) :=
  isPolyStableOn_verySimpleBipartiteRegion
    (isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_area_sum hγ hγ₁ hδ hδ₁ hPB)

/-- End-to-end `(n * m)^5` perturbation bound for basic bipartite regions satisfying
`(γ₁ + 1) * (δ₁ + 1) ≤ s`. -/
theorem bipartitePerturbationRatio_le_of_mul_le_sum {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hφ : (γ₁ + 1) * (δ₁ + 1) ≤ s)
    (hmem : (C, D) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 :=
  bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion
    (isFullyBipartiteGraphic_basicBipartiteRegion_of_mul_le_sum hγ hγ₁ hδ hδ₁ hφ) hmem

/-- End-to-end `(n * m)^5` perturbation bound for basic bipartite regions satisfying the quadratic
degree-sum criterion. -/
theorem bipartitePerturbationRatio_le_of_quadratic {s n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hquad : ((s : ℤ) - (m : ℤ) * δ₂ - ((γ₂ : ℤ) - 1) * ((δ₁ : ℤ) - δ₂)) *
        ((n : ℤ) * γ₁ - (s : ℤ) - ((n : ℤ) - δ₁ - 1) * ((γ₁ : ℤ) - γ₂)) ≤
      (γ₂ : ℤ) * ((n : ℤ) - δ₁) * ((δ₁ : ℤ) - δ₂) * ((γ₁ : ℤ) - γ₂))
    (hmem : (C, D) ∈ basicBipartiteRegion s n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 :=
  bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_basicBipartiteRegion
    (isFullyBipartiteGraphic_basicBipartiteRegion_of_quadratic hγ hγ₁ hδ hδ₁ hquad) hmem

/-- End-to-end `(n * m)^5` perturbation bound for very simple bipartite regions satisfying the
discriminant square-root interval criterion. -/
theorem bipartitePerturbationRatio_le_of_sqrt_bounds {n γ₁ γ₂ m δ₁ δ₂ : ℕ}
    {C : Fin n → ℕ} {D : Fin m → ℕ}
    (hγ : γ₂ < γ₁) (hγ₁ : γ₁ ≤ m) (hδ : δ₂ < δ₁) (hδ₁ : δ₁ ≤ n)
    (hA : ((δ₁ : ℝ) - δ₂) + ((γ₁ : ℝ) - γ₂) ≤ (δ₂ : ℝ) * ((m : ℝ) - γ₁))
    (hlo : (Real.sqrt ((δ₂ : ℝ) * ((m : ℝ) - γ₁) - ((δ₁ : ℝ) - δ₂) - ((γ₁ : ℝ) - γ₂)) -
        Real.sqrt ((γ₂ : ℝ) * ((n : ℝ) - δ₁))) ^ 2 ≤ ((δ₁ : ℝ) - δ₂) * ((γ₁ : ℝ) - γ₂))
    (hhi : ((δ₁ : ℝ) - δ₂) * ((γ₁ : ℝ) - γ₂) ≤
      (Real.sqrt ((δ₂ : ℝ) * ((m : ℝ) - γ₁) - ((δ₁ : ℝ) - δ₂) - ((γ₁ : ℝ) - γ₂)) +
        Real.sqrt ((γ₂ : ℝ) * ((n : ℝ) - δ₁))) ^ 2)
    (hmem : (C, D) ∈ verySimpleBipartiteRegion n γ₁ γ₂ m δ₁ δ₂) :
    bipartitePerturbationRatio C D ≤ ((n * m : ℕ) : ℝ) ^ 5 :=
  bipartitePerturbationRatio_le_of_isFullyBipartiteGraphic_verySimpleBipartiteRegion
    (isFullyBipartiteGraphic_verySimpleBipartiteRegion_of_sqrt_bounds hγ hγ₁ hδ hδ₁ hA hlo hhi)
    hmem

end BipartitePStabilityCorollaries

end Papers.arxiv_2610_35777
