module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import Papers.arxiv_2606_28634.Defs

import PaperLib.Combinatorics.GraphFactor.SimpleBipartite

/-!
# Heinrich-Type Equivalent Criterion for Equitable $\boldsymbol{\rho}$-Latin Rectangles

Equivalence between the bipartite capacity-cut conditions `NCond4`--`NCond5`
(`\eqref{ncond4}`--`\eqref{ncond5}`) and the Heinrich-type deleted-subgraph condition
`HeinrichEquivCond` from Remark 3.1 of *The Andersen-Hoffman Theorem for
Equitable Rectangles* (`arXiv:2606.28634v1`), together with an explicit counterexample showing that
the standalone equivalence requires the upper bound of `\eqref{ncond1}`.

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `heinrichEquivCond_iff_nCond4_and_nCond5`: under `1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`, and the
  upper bound `ρ ℓ - |M_ℓ| ≤ 2 * (n - r) * ⌈ρ ℓ / n⌉ - d ℓ` of `NCond1`, `HeinrichEquivCond` is
  equivalent to `NCond4 ∧ NCond5`.
- `isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond`: combined with
  `IsEquitablyAdmissible`, `NCond4 ∧ NCond5` is unconditionally equivalent to `HeinrichEquivCond`.
- `heinrichCounterexampleRect`, `heinrichCounterexampleRect_apply`,
  `heinrichCounterexampleRect_props`, `exists_nCond4_and_nCond5_not_heinrichEquivCond`: explicit
  symmetric `2 × 2` Latin rectangle over `Fin 3` (`n = 3, r = 2, k = 3`, `ρ = ![3, 3, 3]`,
  `d = ![1, 0, 0]`) satisfying all standing hypotheses, `NCond4`, and `NCond5`, while violating
  `HeinrichEquivCond` at `I = ∅` and `K = {0}`.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Remark 3.1 (`\label{rmkequivcond}`, lines 517--526), connecting `\eqref{ncond4}`--`\eqref{ncond5}`
  in Theorem 1.3 to the Heinrich--Hell--Kirkpatrick--Liu criterion (Theorem 2.2) and the
  Cymer--Kano criterion (Theorem 2.3):
  `heinrichEquivCond_iff_nCond4_and_nCond5`,
  `isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond`,
  `heinrichCounterexampleRect`, `heinrichCounterexampleRect_props`,
  `exists_nCond4_and_nCond5_not_heinrichEquivCond`.

## Formalization Notes

- **Remark 3.1 (`\label{rmkequivcond}`, lines 517--526, formalization note)**: Within the context
  of Theorem 1.3, where `M` is assumed equitably `(ρ, d)`-admissible, the
  displayed inequality over all `I ⊆ [r]` and `K ⊆ [k]` is unconditionally equivalent to
  `\eqref{ncond4}` and `\eqref{ncond5}`
  (`isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond`). Read as a standalone
  equivalence on general equitable `ρ`-Latin rectangles, however, it relies on the upper bound
  `ρ_ℓ - |M_ℓ| ≤ 2(n - r)⌈ρ_ℓ / n⌉ - d_ℓ` from `\eqref{ncond1}` both to guarantee `g(ℓ) ≤ f(ℓ)`
  on free symbols when invoking Theorem 2.2 and to ensure that
  forced-symbol summands (`n ∣ ρ_ℓ`) vanish when `K` ranges over arbitrary subsets of `[k]` rather
  than subsets of `Y = {ℓ ∈ [k] : n ∤ ρ_ℓ}` (`heinrichEquivCond_iff_nCond4_and_nCond5`,
  `exists_nCond4_and_nCond5_not_heinrichEquivCond`).
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Private Bipartite `(g, f)`-Factor Auxiliary Definitions and Bounds -/

section HeinrichEquivalence

private noncomputable def freeBipartiteGraph (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : SimpleGraph (Fin r ⊕ freeSymbols n ρ) :=
  SimpleGraph.ofBipartiteRel fun i y ↦ ((rowSymbolCount M) i y.1 : ℤ) < ⌈(ρ y.1 : ℚ) / (n : ℚ)⌉

private lemma freeBipartiteGraph_adj_inl_inr (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (i : Fin r) (y : freeSymbols n ρ) :
    (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y) ↔
      ((rowSymbolCount M) i y.1 : ℤ) < ⌈(ρ y.1 : ℚ) / (n : ℚ)⌉ :=
  SimpleGraph.ofBipartiteRel_adj_inl_inr _ i y

private lemma freeBipartiteGraph_bipartite (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (∀ x₁ x₂, ¬ (freeBipartiteGraph n ρ M).Adj (.inl x₁) (.inl x₂)) ∧
      (∀ y₁ y₂, ¬ (freeBipartiteGraph n ρ M).Adj (.inr y₁) (.inr y₂)) :=
  SimpleGraph.ofBipartiteRel_bipartite _

private def rowDegZ (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) : ℤ :=
  ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n

private def symUpperZ (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) : ℤ :=
  (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ

private noncomputable def symLowerSlackZ (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) : ℤ :=
  (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋

private def symLowerRoundZ (n r : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) : ℤ :=
  (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
    (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) - ρ ℓ

private noncomputable def symLowerZ (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) : ℤ :=
  max (symLowerSlackZ n ρ d M ℓ) (max (symLowerRoundZ n r ρ ℓ) 0)

private noncomputable def heinrichLower (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Fin r ⊕ freeSymbols n ρ → ℕ :=
  Sum.elim (fun _ ↦ (rowDegZ n ρ).toNat) (fun y ↦ (symLowerZ n ρ d M y.1).toNat)

private def heinrichUpper (n r : ℕ) {k : ℕ} (ρ : Fin k → ℕ) : Fin r ⊕ freeSymbols n ρ → ℕ :=
  Sum.elim (fun _ ↦ (rowDegZ n ρ).toNat) (fun y ↦ (symUpperZ n ρ y.1).toNat)

private lemma rowDegZ_nonneg {n k : ℕ} (hn : 1 ≤ n) {ρ : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) : 0 ≤ rowDegZ n ρ := by
  have hle := hρ.le_sum_ceil_div hn
  dsimp [rowDegZ]; omega

private lemma symUpperZ_nonneg {n k : ℕ} (hn : 1 ≤ n) (ρ : Fin k → ℕ) (ℓ : Fin k) :
    0 ≤ symUpperZ n ρ ℓ := by
  have hle := le_mul_ceil_div (ρ ℓ) hn
  dsimp [symUpperZ]; omega

private lemma symLowerZ_nonneg (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) : 0 ≤ symLowerZ n ρ d M ℓ := by
  dsimp [symLowerZ]; omega

private lemma symLowerRoundZ_le_symUpperZ {n r k : ℕ} (hr : r ≤ n) (ρ : Fin k → ℕ)
    (ℓ : Fin k) : symLowerRoundZ n r ρ ℓ ≤ symUpperZ n ρ ℓ := by
  have hfc : ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := Int.floor_le_ceil _
  have hnr : 0 ≤ ((n : ℤ) - r) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) :=
    mul_nonneg (by omega) (by omega)
  dsimp [symLowerRoundZ, symUpperZ]; linarith

private lemma symLowerSlackZ_le_symUpperZ {n r k : ℕ} {ρ d : Fin k → ℕ}
    {M : Matrix (Fin r) (Fin r) (Fin k)} {ℓ : Fin k}
    (h1 : (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ) :
    symLowerSlackZ n ρ d M ℓ ≤ symUpperZ n ρ ℓ := by
  dsimp [symLowerSlackZ, symUpperZ]
  suffices hfl :
      (r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ≤
        ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ by omega
  rw [Int.le_floor]
  have h2 :
      2 * ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ)) ≤
        (ρ ℓ : ℤ) + (symbolCount M) ℓ - d ℓ := by linarith
  have h2q :
      2 * (((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ -
        ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) : ℤ) : ℚ) ≤
        (ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ := by exact_mod_cast h2
  linarith

private lemma symLowerZ_le_symUpperZ {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {ρ d : Fin k → ℕ} {M : Matrix (Fin r) (Fin r) (Fin k)} {ℓ : Fin k}
    (h1 : (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ) :
    symLowerZ n ρ d M ℓ ≤ symUpperZ n ρ ℓ :=
  max_le (symLowerSlackZ_le_symUpperZ h1)
    (max_le (symLowerRoundZ_le_symUpperZ hr ρ ℓ) (symUpperZ_nonneg hn ρ ℓ))

private lemma symUpperZ_eq_zero_of_dvd {n k : ℕ} (hn : 1 ≤ n) {ρ : Fin k → ℕ} {ℓ : Fin k}
    (h : n ∣ ρ ℓ) : symUpperZ n ρ ℓ = 0 := by
  dsimp [symUpperZ]; linarith [mul_ceil_div_eq_of_dvd hn h]

private lemma heinrichLower_le_heinrichUpper {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    {ρ d : Fin k → ℕ} {M : Matrix (Fin r) (Fin r) (Fin k)}
    (h1 : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ)
    (v : Fin r ⊕ freeSymbols n ρ) :
    heinrichLower n ρ d M v ≤ heinrichUpper n r ρ v := by
  rcases v with _ | y
  · exact le_rfl
  · exact Int.toNat_le_toNat (symLowerZ_le_symUpperZ hn hr (h1 y.1))

private lemma card_filter_adj_left_eq_etaSym (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) [DecidableRel (freeBipartiteGraph n ρ M).Adj]
    (I : Finset (Fin r)) (y : freeSymbols n ρ) :
    (I.filter fun i : Fin r ↦ (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card =
      (etaSym n ρ M) I y.1 := by
  have hy : ¬ n ∣ ρ y.1 := (mem_freeSymbols_iff n ρ y.1).mp y.2
  rw [etaSym_def]
  simp [hy, freeBipartiteGraph_adj_inl_inr]

private lemma card_filter_adj_right_subtype_eq_etaRow (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) [DecidableRel (freeBipartiteGraph n ρ M).Adj]
    (K : Finset (Fin k)) (i : Fin r) :
    ((K.subtype (· ∈ freeSymbols n ρ)).filter fun y ↦
      (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card = (etaRow n ρ M) K i := by
  rw [etaRow_def, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1; ext ℓ
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_subtype,
    Function.Embedding.coeFn_mk, Subtype.exists, freeBipartiteGraph_adj_inl_inr,
    mem_freeSymbols_iff]
  exact ⟨fun ⟨a, ha, ⟨haK, hcnt⟩, hEq⟩ ↦ hEq ▸ ⟨haK, ha, hcnt⟩,
    fun ⟨hK, ha, hcnt⟩ ↦ ⟨ℓ, ha, ⟨hK, hcnt⟩, rfl⟩⟩

private lemma sum_subtype_freeSymbols_eq {n k : ℕ} {ρ : Fin k → ℕ} (S : Finset (Fin k))
    {φ : Fin k → ℤ} (hφ : ∀ ℓ : Fin k, n ∣ ρ ℓ → φ ℓ = 0) :
    ∑ y ∈ S.subtype (· ∈ freeSymbols n ρ), φ y.1 = ∑ ℓ ∈ S, φ ℓ := by
  rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases h : ℓ ∈ freeSymbols n ρ
  · simp [h]
  · simp [h, hφ ℓ (not_not.mp ((mem_freeSymbols_iff n ρ ℓ).not.mp h))]

private lemma forall_finset_freeSymbols_iff {n k : ℕ} {ρ : Fin k → ℕ}
    {P : Finset (freeSymbols n ρ) → Prop} :
    (∀ K' : Finset (freeSymbols n ρ), P K') ↔
      ∀ K : Finset (Fin k), P (K.subtype (· ∈ freeSymbols n ρ)) :=
  ⟨fun h K ↦ h _, fun h K' ↦ by
    have hsub :
        (K'.map ⟨Subtype.val, Subtype.val_injective⟩).subtype (· ∈ freeSymbols n ρ) = K' := by
      ext y; simp
    exact hsub ▸ h _⟩

private lemma forall_subset_freeSymbols_iff {n k : ℕ} {ρ : Fin k → ℕ}
    {P : Finset (freeSymbols n ρ) → Prop} :
    (∀ B : Finset (freeSymbols n ρ), P B) ↔
      ∀ K ⊆ freeSymbols n ρ, P (K.subtype (· ∈ freeSymbols n ρ)) :=
  ⟨fun h K _ ↦ h _, fun h B ↦ by
    let K : Finset (Fin k) := B.map ⟨Subtype.val, Subtype.val_injective⟩
    have hK : K ⊆ freeSymbols n ρ := fun _ hℓ ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hℓ; exact y.2
    have hsub : K.subtype (· ∈ freeSymbols n ρ) = B := by ext y; simp [K]
    exact hsub ▸ h K hK⟩

private lemma heinrich_compl_iff_heinrichEquivCond {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    [DecidableRel (freeBipartiteGraph n ρ M).Adj]
    (h1 : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ) :
    (∀ (I : Finset (Fin r)) (K' : Finset (freeSymbols n ρ)),
      (∑ i ∈ I,
        max ((heinrichLower n ρ d M (.inl i) : ℤ) -
          ((K'.filter fun y ↦
            (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℤ)) 0) +
      (∑ y ∈ K',
        max ((heinrichLower n ρ d M (.inr y) : ℤ) -
          ((I.filter fun i ↦
            (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℤ)) 0) ≤
      (∑ i ∈ Iᶜ, (heinrichUpper n r ρ (.inl i) : ℤ)) +
        ∑ y ∈ K'ᶜ, (heinrichUpper n r ρ (.inr y) : ℤ)) ↔
    (HeinrichEquivCond n ρ d M) := by
  rw [heinrichEquivCond_iff]
  simp_rw [forall_finset_freeSymbols_iff]
  have hrow_cast : ((rowDegZ n ρ).toNat : ℤ) = rowDegZ n ρ :=
    Int.toNat_of_nonneg (rowDegZ_nonneg hn hρ)
  refine forall₂_congr fun I K ↦ ?_
  dsimp only [heinrichLower, heinrichUpper, Sum.elim_inl, Sum.elim_inr]
  rw [ge_iff_le]
  have hL1 :
      (∑ i ∈ I,
        max (((rowDegZ n ρ).toNat : ℤ) -
          (((K.subtype (· ∈ freeSymbols n ρ)).filter fun y ↦
            (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℤ)) 0) =
      ∑ i ∈ I, max (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n - (etaRow n ρ M) K i) 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow_cast, card_filter_adj_right_subtype_eq_etaRow]; rfl
  have hL2 :
      (∑ y ∈ K.subtype (· ∈ freeSymbols n ρ),
        max (((symLowerZ n ρ d M y.1).toNat : ℤ) -
          ((I.filter fun i ↦
            (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℤ)) 0) =
      ∑ ℓ ∈ K,
        max (symLowerRoundZ n r ρ ℓ - (etaSym n ρ M) I ℓ)
          (max (symLowerSlackZ n ρ d M ℓ - (etaSym n ρ M) I ℓ) 0) := by
    have hterm : ∀ y : freeSymbols n ρ,
        max (((symLowerZ n ρ d M y.1).toNat : ℤ) -
          ((I.filter fun i ↦
            (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℤ)) 0 =
        max (symLowerRoundZ n r ρ y.1 - (etaSym n ρ M) I y.1)
          (max (symLowerSlackZ n ρ d M y.1 - (etaSym n ρ M) I y.1) 0) := fun y ↦ by
      rw [Int.toNat_of_nonneg (symLowerZ_nonneg n ρ d M y.1),
        card_filter_adj_left_eq_etaSym]
      dsimp [symLowerZ]; omega
    simp_rw [hterm]
    refine sum_subtype_freeSymbols_eq K
      (φ := fun ℓ ↦ max (symLowerRoundZ n r ρ ℓ - (etaSym n ρ M) I ℓ)
        (max (symLowerSlackZ n ρ d M ℓ - (etaSym n ρ M) I ℓ) 0)) fun ℓ hdiv ↦ ?_
    have hle0 : symLowerZ n ρ d M ℓ ≤ 0 := by
      simpa [symUpperZ_eq_zero_of_dvd hn hdiv] using symLowerZ_le_symUpperZ hn hr (h1 ℓ)
    dsimp [symLowerZ] at hle0; omega
  have hR1 :
      (∑ _i ∈ Iᶜ, ((rowDegZ n ρ).toNat : ℤ)) = ((r : ℤ) - I.card) * rowDegZ n ρ := by
    have hIcard : I.card ≤ r := by simpa using I.card_le_univ
    rw [Finset.sum_const, nsmul_eq_mul, hrow_cast, Finset.card_compl, Fintype.card_fin]
    congr 1; omega
  have hKc : (K.subtype (· ∈ freeSymbols n ρ))ᶜ =
      (Finset.univ \ K).subtype (· ∈ freeSymbols n ρ) := by ext y; simp
  have hR2 :
      (∑ y ∈ (K.subtype (· ∈ freeSymbols n ρ))ᶜ, ((symUpperZ n ρ y.1).toNat : ℤ)) =
      ∑ ℓ ∈ Finset.univ \ K, symUpperZ n ρ ℓ := by
    rw [hKc]
    have hterm : ∀ y : freeSymbols n ρ,
        ((symUpperZ n ρ y.1).toNat : ℤ) = symUpperZ n ρ y.1 := fun y ↦
      Int.toNat_of_nonneg (symUpperZ_nonneg hn ρ y.1)
    simp_rw [hterm]
    exact sum_subtype_freeSymbols_eq (Finset.univ \ K) fun ℓ hdiv ↦
      symUpperZ_eq_zero_of_dvd hn hdiv
  rw [hL1, hL2, hR1, hR2]; rfl

private lemma cymerKano_iff_nCond4_and_nCond5 {n r k : ℕ}
    (hn : 1 ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    (M : Matrix (Fin r) (Fin r) (Fin k))
    [DecidableRel (freeBipartiteGraph n ρ M).Adj] :
    ((∀ I : Finset (Fin r),
        ∑ i ∈ I, heinrichLower n ρ d M (.inl i) ≤
          ∑ y : freeSymbols n ρ,
            min (heinrichUpper n r ρ (.inr y))
              (I.filter fun i ↦ (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card) ∧
      (∀ B : Finset (freeSymbols n ρ),
        ∑ y ∈ B, heinrichLower n ρ d M (.inr y) ≤
          ∑ i : Fin r,
            min (heinrichUpper n r ρ (.inl i))
              (B.filter fun y ↦ (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card)) ↔
    (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  rw [nCond4_iff, nCond5_iff, forall_subset_freeSymbols_iff]
  have hrow_cast : ((rowDegZ n ρ).toNat : ℤ) = rowDegZ n ρ :=
    Int.toNat_of_nonneg (rowDegZ_nonneg hn hρ)
  refine and_congr (forall_congr' fun I ↦ ?_) (forall₂_congr fun K hK ↦ ?_)
  · rw [← Int.ofNat_le]
    dsimp only [heinrichLower, heinrichUpper, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_const, smul_eq_mul, Nat.cast_mul, hrow_cast, Nat.cast_sum]
    have hRHS :
        (∑ y : freeSymbols n ρ,
          ((min (symUpperZ n ρ y.1).toNat
            (I.filter fun i ↦
              (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card : ℕ) : ℤ)) =
        ∑ ℓ ∈ freeSymbols n ρ, min (symUpperZ n ρ ℓ) ((etaSym n ρ M) I ℓ) := by
      rw [← Finset.sum_coe_sort (freeSymbols n ρ)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Nat.cast_min, Int.toNat_of_nonneg (symUpperZ_nonneg hn ρ y.1),
        card_filter_adj_left_eq_etaSym]
    rw [hRHS]; rfl
  · dsimp only [heinrichLower, heinrichUpper, Sum.elim_inl, Sum.elim_inr]
    rw [← Int.ofNat_le, Nat.cast_sum, Nat.cast_sum]
    have hLHS :
        (∑ y ∈ K.subtype (· ∈ freeSymbols n ρ), ((symLowerZ n ρ d M y.1).toNat : ℤ)) =
        ∑ ℓ ∈ K,
          max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋)
            (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
                (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) := by
      have h1' : ∀ y : freeSymbols n ρ,
          ((symLowerZ n ρ d M y.1).toNat : ℤ) = symLowerZ n ρ d M y.1 := fun y ↦
        Int.toNat_of_nonneg (symLowerZ_nonneg n ρ d M y.1)
      simp_rw [h1']
      rw [Finset.sum_subtype_of_mem _ fun ℓ hℓ ↦ hK hℓ]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp [symLowerZ, symLowerSlackZ, symLowerRoundZ]
      rw [add_comm ((n : ℤ) * _)]
    have hRHS :
        (∑ i : Fin r,
          ((min (rowDegZ n ρ).toNat
            (((K.subtype (· ∈ freeSymbols n ρ)).filter fun y ↦
              (freeBipartiteGraph n ρ M).Adj (.inl i) (.inr y)).card) : ℕ) : ℤ)) =
        ∑ i : Fin r, min (rowDegZ n ρ) ((etaRow n ρ M) K i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_min, hrow_cast, card_filter_adj_right_subtype_eq_etaRow]
    rw [hLHS, hRHS]; rfl

/-! ### 2. Main Heinrich Equivalence Theorems -/

/-- Under `1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`, and the upper bound
`(ρ ℓ : ℤ) - symbolCount M ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / n⌉ - d ℓ` of `NCond1` for all
`ℓ : Fin k`, the deleted-subgraph condition `HeinrichEquivCond n ρ d M` over all
`I : Finset (Fin r)` and `K : Finset (Fin k)` is equivalent to `NCond4 n ρ M` and
`NCond5 n ρ d M`. -/
theorem heinrichEquivCond_iff_nCond4_and_nCond5 {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (h1 : ∀ ℓ : Fin k,
      (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ) :
    (HeinrichEquivCond n ρ d M) ↔ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  classical
  have hbip := freeBipartiteGraph_bipartite n ρ M
  have hgf := heinrichLower_le_heinrichUpper hn hr h1
  rw [← heinrich_compl_iff_heinrichEquivCond hn hr hρ h1,
    ← SimpleGraph.hasGFFactor_sum_iff_heinrich_compl hbip hgf,
    SimpleGraph.hasGFFactor_sum_iff_cymerKano hbip hgf,
    cymerKano_iff_nCond4_and_nCond5 hn hρ M]

/-- When paired with equitable `(ρ, d)`-admissibility (`IsEquitablyAdmissible n ρ d M`),
`NCond4 n ρ M ∧ NCond5 n ρ d M` is unconditionally equivalent to `HeinrichEquivCond n ρ d M`. -/
theorem isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    ((IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M)) ↔
      ((IsEquitablyAdmissible n ρ d M) ∧ (HeinrichEquivCond n ρ d M)) :=
  and_congr_right fun hadm ↦
    (heinrichEquivCond_iff_nCond4_and_nCond5 hn hr hρ fun ℓ ↦
      ((nCond1_iff n ρ d M).mp ((isEquitablyAdmissible_iff n ρ d M).mp hadm).2.1 ℓ).2).symm

end HeinrichEquivalence

/-! ### 3. Sharpness Counterexample Without the Upper Bound of `NCond1` -/

section Counterexample

/-- Symmetric `2 × 2` Latin rectangle over `Fin 3` placing `1` on the main diagonal and `2` off
the diagonal, witnessing that `HeinrichEquivCond` can fail despite `NCond4` and `NCond5` when the
upper bound of `NCond1` is omitted. -/
def heinrichCounterexampleRect : Matrix (Fin 2) (Fin 2) (Fin 3) :=
  Matrix.of fun i j ↦ if i = j then 1 else 2

@[simp, grind =]
lemma heinrichCounterexampleRect_apply (i j : Fin 2) :
    heinrichCounterexampleRect i j = if i = j then 1 else 2 := rfl

private lemma freeSymbols_three_const_eq_empty :
    freeSymbols 3 (![3, 3, 3] : Fin 3 → ℕ) = ∅ := by
  rw [freeSymbols_def, Finset.filter_eq_empty_iff]; intro ℓ _; fin_cases ℓ <;> decide

private lemma ceil_and_floor_three_const (ℓ : Fin 3) :
    ⌈((![3, 3, 3] : Fin 3 → ℕ) ℓ : ℚ) / 3⌉ = 1 ∧
      ⌊((![3, 3, 3] : Fin 3 → ℕ) ℓ : ℚ) / 3⌋ = 1 := by
  fin_cases ℓ <;> norm_num

private lemma symbolCount_heinrichCounterexampleRect_zero :
    (symbolCount heinrichCounterexampleRect) 0 = 0 := by
  rw [symbolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ _; fin_cases i <;> fin_cases j <;> decide

/-- For `n = 3`, `r = 2`, `k = 3`, `ρ = ![3, 3, 3]`, and `d = ![1, 0, 0]`, the matrix
`heinrichCounterexampleRect` satisfies `IsSymbolBudget`, `IsDiagonalTail`, `IsSymm`,
`IsExternallySymmetric`, `IsLatinRectangle`, `IsEquitableRhoLatinRect`, `NCond4`, and `NCond5`,
yet violates `HeinrichEquivCond` (at `I = ∅` and `K = {0}`). -/
theorem heinrichCounterexampleRect_props :
    IsSymbolBudget 3 ![3, 3, 3] ∧ IsDiagonalTail 3 2 ![1, 0, 0] ∧
      heinrichCounterexampleRect.IsSymm ∧ (IsExternallySymmetric heinrichCounterexampleRect) ∧
      IsLatinRectangle heinrichCounterexampleRect ∧
      (IsEquitableRhoLatinRect 3 ![3, 3, 3] heinrichCounterexampleRect) ∧
      (NCond4 3 ![3, 3, 3] heinrichCounterexampleRect) ∧
      (NCond5 3 ![3, 3, 3] ![1, 0, 0] heinrichCounterexampleRect) ∧
      ¬ (HeinrichEquivCond 3 ![3, 3, 3] ![1, 0, 0] heinrichCounterexampleRect) := by
  have hsymm : heinrichCounterexampleRect.IsSymm :=
    IsSymm.ext fun i j ↦ by simp [heinrichCounterexampleRect_apply, eq_comm]
  have hlatin : IsLatinRectangle heinrichCounterexampleRect := by
    refine isLatinRectangle_iff.mpr ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_⟩
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [heinrichCounterexampleRect_apply]
    · fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [heinrichCounterexampleRect_apply]
  have hconst : (![3, 3, 3] : Fin 3 → ℕ) = fun _ ↦ 3 := by ext ℓ; fin_cases ℓ <;> rfl
  have hc : ∀ ℓ : Fin 3, ⌈((![3, 3, 3] : Fin 3 → ℕ) ℓ : ℚ) / 3⌉ = 1 :=
    fun ℓ ↦ (ceil_and_floor_three_const ℓ).1
  have hf : ∀ ℓ : Fin 3, ⌊((![3, 3, 3] : Fin 3 → ℕ) ℓ : ℚ) / 3⌋ = 1 :=
    fun ℓ ↦ (ceil_and_floor_three_const ℓ).2
  refine ⟨isSymbolBudget_iff _ _ |>.mpr ⟨fun ℓ ↦ by fin_cases ℓ <;> decide, by decide⟩,
    by rw [isDiagonalTail_iff]; decide, hsymm, IsSymm.isExternallySymmetric hsymm,
    hlatin, ?_, ?_, ?_, ?_⟩
  · rw [hconst]
    exact (isEquitableRhoLatinRect_const_iff_isLatinRectangle
      (by decide) (by decide) heinrichCounterexampleRect).mpr hlatin
  · rw [nCond4_iff]; intro I; simp [hc, freeSymbols_three_const_eq_empty]
  · rw [nCond5_iff]; intro K hK
    rw [freeSymbols_three_const_eq_empty, Finset.subset_empty] at hK; subst hK
    simp [hc, etaRow_def]
  · rw [heinrichEquivCond_iff]; intro hH
    have h0 := hH ∅ {0}
    have heta : (etaSym 3 ![3, 3, 3] heinrichCounterexampleRect) ∅ 0 = 0 := by rw [etaSym_def]; simp
    simp only [Nat.cast_ofNat, hc, hf, Finset.card_empty, CharP.cast_eq_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self,
      mul_zero, zero_add, Finset.sum_empty, Finset.sum_singleton,
      symbolCount_heinrichCounterexampleRect_zero, heta] at h0
    have hcompl : ∑ ℓ ∈ (Finset.univ : Finset (Fin 3)) \ {0},
        ((3 : ℤ) - (![3, 3, 3] : Fin 3 → ℕ) ℓ) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ by fin_cases ℓ <;> rfl
    rw [hcompl] at h0; norm_num at h0

/-- Without the upper bound of `NCond1`, there exist a symbol budget `ρ : Fin 3 → ℕ`, a diagonal
tail `d : Fin 3 → ℕ`, and a symmetric (hence externally symmetric) `2 × 2` equitable `ρ`-Latin
rectangle `M` of order `3` satisfying `NCond4` and `NCond5` while failing `HeinrichEquivCond`. -/
theorem exists_nCond4_and_nCond5_not_heinrichEquivCond :
    ∃ (ρ d : Fin 3 → ℕ) (M : Matrix (Fin 2) (Fin 2) (Fin 3)),
      IsSymbolBudget 3 ρ ∧ IsDiagonalTail 3 2 d ∧ M.IsSymm ∧ (IsExternallySymmetric M) ∧
        IsLatinRectangle M ∧ (IsEquitableRhoLatinRect 3 ρ M) ∧ (NCond4 3 ρ M) ∧ (NCond5 3 ρ d M) ∧
        ¬ (HeinrichEquivCond 3 ρ d M) :=
  ⟨![3, 3, 3], ![1, 0, 0], heinrichCounterexampleRect, heinrichCounterexampleRect_props⟩

end Counterexample

end Papers.arxiv_2606_28634
