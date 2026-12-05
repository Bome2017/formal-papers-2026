module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2603_06489.Defs
public import Papers.arxiv_2603_06489.Simplex

import Papers.arxiv_2603_06489.MDSBound

/-!
# Optimality Conjecture for Simplex Codes and Unconditional `k = 2` Case

This module formalizes the Section 3 optimality conjecture of Bertuzzo–Ravagnani–Yaakobi
(`arXiv:2603.06489`) and proves its unconditional `k = 2` (and `k = 1`) cases:

* `simplexOptimalCoverageDepthConjectureFor`, `simplexOptimalCoverageDepthConjecture`:
  the open conjecture that for every finite field `F` and `2 ≤ k`, the `k`-dimensional projective
  simplex code `TauCeti.simplexCode F (Fin k → F)` achieves the optimal coverage depth
  `optCoverageDepth F (Fintype.card (Projectivization F (Fin k → F))) k` (Problem B /
  `second_problem`).
* `optCoverageDepth_le_expectedCoverageDepth_simplexCode` and
  `simplexOptimalCoverageDepthConjectureFor_iff_forall_le`: equivalence with having minimal
  expected coverage depth among all `k`-dimensional linear codes of length `n = |ℙ(F^k)|`.
* `isMDS_simplexCode_fin_one`, `isMDS_simplexCode_fin_two`: the `1`-dimensional and
  `2`-dimensional projective simplex codes are MDS codes.
* `expectedCoverageDepth_simplexCode_fin_two`, `expectedCoverageDepth_simplexCode_fin_two_eq_opt`,
  `simplexOptimalCoverageDepthConjectureFor_fin_two`, and
  `expectedCoverageDepth_eq_simplexCode_fin_two_iff_isMDS`: unconditional calculation
  $\mathbb{E}[\mathcal{S}_2(F)] = 2 + 1/q = (q+1)(H_{q+1} - H_{q-1})$, proof of the `k = 2`
  case of the optimality conjecture for every finite field `F`, and characterization of all
  optimal `[q + 1, 2]_q` codes as MDS codes.
-/

public section

noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_2603_06489

/-! ### The Section 3 Simplex Optimality Conjecture -/

section Conjecture

/-- Dimension-wise predicate asserting that the `k`-dimensional projective simplex code over `F`
attains the optimal expected coverage depth `optCoverageDepth F n k` for
`n = Fintype.card (Projectivization F (Fin k → F))`. -/
def simplexOptimalCoverageDepthConjectureFor (F : Type*) [Field F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] : Prop :=
  expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) =
    optCoverageDepth F (Fintype.card (Projectivization F (Fin k → F))) k

/-- Unfolding formula for `simplexOptimalCoverageDepthConjectureFor`. -/
theorem simplexOptimalCoverageDepthConjectureFor_def (F : Type*) [Field F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    simplexOptimalCoverageDepthConjectureFor F k =
      (expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) =
        optCoverageDepth F (Fintype.card (Projectivization F (Fin k → F))) k) :=
  (rfl)

/-- Simplifier equivalence for `simplexOptimalCoverageDepthConjectureFor`. -/
@[simp, grind =]
theorem simplexOptimalCoverageDepthConjectureFor_iff (F : Type*) [Field F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    simplexOptimalCoverageDepthConjectureFor F k ↔
      expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) =
        optCoverageDepth F (Fintype.card (Projectivization F (Fin k → F))) k :=
  Iff.rfl

/-- **Section 3 Conjecture (`arXiv:2603.06489`)**: for every finite field `F` and `2 ≤ k`, the
`k`-dimensional projective simplex code `TauCeti.simplexCode F (Fin k → F)` solves Problem B
(`optCoverageDepth F n k`, with `n = (q^k - 1)/(q - 1)`). -/
def simplexOptimalCoverageDepthConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 2 ≤ k →
    ∀ [Fintype (Projectivization F (Fin k → F))]
      [Nonempty (Projectivization F (Fin k → F))],
      simplexOptimalCoverageDepthConjectureFor F k

/-- Unfolding formula for `simplexOptimalCoverageDepthConjecture`. -/
theorem simplexOptimalCoverageDepthConjecture_def :
    simplexOptimalCoverageDepthConjecture =
      (∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 2 ≤ k →
        ∀ [Fintype (Projectivization F (Fin k → F))]
          [Nonempty (Projectivization F (Fin k → F))],
          simplexOptimalCoverageDepthConjectureFor F k) :=
  (rfl)

/-- Simplifier equivalence for `simplexOptimalCoverageDepthConjecture`. -/
@[simp, grind =]
theorem simplexOptimalCoverageDepthConjecture_iff :
    simplexOptimalCoverageDepthConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 2 ≤ k →
        ∀ [Fintype (Projectivization F (Fin k → F))]
          [Nonempty (Projectivization F (Fin k → F))],
          simplexOptimalCoverageDepthConjectureFor F k :=
  Iff.rfl

/-- Instantiates `simplexOptimalCoverageDepthConjecture` at a given finite field `F` and dimension
`k ≥ 2`. -/
theorem simplexOptimalCoverageDepthConjecture.at
    (h : simplexOptimalCoverageDepthConjecture) (F : Type) [Field F] [Finite F] {k : ℕ}
    (hk : 2 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    simplexOptimalCoverageDepthConjectureFor F k := by
  let _ : Fintype F := Fintype.ofFinite F
  exact simplexOptimalCoverageDepthConjecture_iff.mp h F k hk

/-- The optimal coverage depth `optCoverageDepth F n k` (`n = |ℙ(F^k)|`) is always at most
`expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F))`. -/
theorem optCoverageDepth_le_expectedCoverageDepth_simplexCode (F : Type*) [Field F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    optCoverageDepth F (Fintype.card (Projectivization F (Fin k → F))) k ≤
      expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) := by
  let e : Fin (Fintype.card (Projectivization F (Fin k → F))) ≃
      Projectivization F (Fin k → F) :=
    (Fintype.equivFin (Projectivization F (Fin k → F))).symm
  let C' := reindex (TauCeti.simplexCode F (Fin k → F)) e
  have hdim : Module.finrank F C' = k := by
    rw [(isPermutationEquivalent_reindex _ e).finrank_eq, TauCeti.finrank_simplexCode,
      Module.finrank_fin_fun]
  rw [← expectedCoverageDepth_reindex (TauCeti.simplexCode F (Fin k → F)) e]
  exact optCoverageDepth_le hdim

/-- `simplexOptimalCoverageDepthConjectureFor F k` holds if and only if every `k`-dimensional
linear code of length `n = |ℙ(F^k)|` has expected coverage depth at least that of
`TauCeti.simplexCode F (Fin k → F)`. -/
theorem simplexOptimalCoverageDepthConjectureFor_iff_forall_le (F : Type*) [Field F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    simplexOptimalCoverageDepthConjectureFor F k ↔
      ∀ C : LinearCode F (Fin (Fintype.card (Projectivization F (Fin k → F)))),
        Module.finrank F C = k →
          expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) ≤
            expectedCoverageDepth C := by
  rw [simplexOptimalCoverageDepthConjectureFor_iff]
  constructor
  · intro h C hC
    rw [h]
    exact optCoverageDepth_le hC
  · intro h
    refine le_antisymm ?_ (optCoverageDepth_le_expectedCoverageDepth_simplexCode F k)
    let e : Fin (Fintype.card (Projectivization F (Fin k → F))) ≃
        Projectivization F (Fin k → F) :=
      (Fintype.equivFin (Projectivization F (Fin k → F))).symm
    let C' := reindex (TauCeti.simplexCode F (Fin k → F)) e
    have hdim : Module.finrank F C' = k := by
      rw [(isPermutationEquivalent_reindex _ e).finrank_eq, TauCeti.finrank_simplexCode,
        Module.finrank_fin_fun]
    rw [optCoverageDepth_def]
    refine le_csInf ⟨expectedCoverageDepth C', ⟨C', hdim, rfl⟩⟩ ?_
    rintro _ ⟨C, hC, rfl⟩
    exact h C hC

end Conjecture

/-! ### Unconditional MDS property and optimality for `k = 1` and `k = 2` -/

section LowDimensionOptimality

/-- The `1`-dimensional projective simplex code `TauCeti.simplexCode F (Fin 1 → F)` is MDS. -/
theorem isMDS_simplexCode_fin_one (F : Type*) [Field F] [DecidableEq F] [Finite F]
    [Fintype (Projectivization F (Fin 1 → F))] :
    IsMDS (TauCeti.simplexCode F (Fin 1 → F)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [TauCeti.isMDS_iff_of_ne_bot TauCeti.simplexCode_ne_bot, TauCeti.finrank_simplexCode,
    TauCeti.hammingMinDist_simplexCode, card_projectivization_fin, Module.finrank_fin_fun]
  simp

/-- Unconditional optimality of the `1`-dimensional projective simplex code. -/
theorem simplexOptimalCoverageDepthConjectureFor_fin_one (F : Type*) [Field F] [Finite F]
    [Fintype (Projectivization F (Fin 1 → F))]
    [Nonempty (Projectivization F (Fin 1 → F))] :
    simplexOptimalCoverageDepthConjectureFor F 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let e : Fin (Fintype.card (Projectivization F (Fin 1 → F))) ≃
      Projectivization F (Fin 1 → F) :=
    (Fintype.equivFin (Projectivization F (Fin 1 → F))).symm
  let C' := reindex (TauCeti.simplexCode F (Fin 1 → F)) e
  have hdim : Module.finrank F C' = 1 := by
    rw [(isPermutationEquivalent_reindex _ e).finrank_eq, TauCeti.finrank_simplexCode,
      Module.finrank_fin_fun]
  have hmds : IsMDS C' := (TauCeti.isMDS_reindex_iff _ e).mpr (isMDS_simplexCode_fin_one F)
  have hcard : Fintype.card (Projectivization F (Fin 1 → F)) = 1 := by
    rw [card_projectivization_fin]
    simp
  rw [simplexOptimalCoverageDepthConjectureFor_iff,
    ← expectedCoverageDepth_reindex (TauCeti.simplexCode F (Fin 1 → F)) e,
    optCoverageDepth_eq_mds_bound_of_exists_isMDS (by omega : 1 ≤ _) ⟨C', hdim, hmds⟩,
    expectedCoverageDepth_eq_of_isMDS hmds, Fintype.card_fin, hdim]

/-- Over any finite field `F`, the `2`-dimensional projective simplex code
`TauCeti.simplexCode F (Fin 2 → F)` has parameters `[q + 1, 2, q]_q` and is therefore MDS. -/
theorem isMDS_simplexCode_fin_two (F : Type*) [Field F] [DecidableEq F] [Finite F]
    [Fintype (Projectivization F (Fin 2 → F))] :
    IsMDS (TauCeti.simplexCode F (Fin 2 → F)) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [TauCeti.isMDS_iff_of_ne_bot TauCeti.simplexCode_ne_bot, TauCeti.finrank_simplexCode,
    TauCeti.hammingMinDist_simplexCode, card_projectivization_fin, Module.finrank_fin_fun]
  simp [Finset.sum_range_succ]
  omega

/-- Closed evaluation of the `2`-dimensional projective simplex code's expected coverage depth:
$$\mathbb{E}[\mathcal{S}_2(F)] = 2 + \frac{1}{|F|}.$$ -/
theorem expectedCoverageDepth_simplexCode_fin_two (F : Type*) [Field F] [Fintype F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [Nonempty (Projectivization F (Fin 2 → F))] :
    expectedCoverageDepth (TauCeti.simplexCode F (Fin 2 → F)) =
      2 + 1 / (Fintype.card F : ℝ) := by
  rw [expectedCoverageDepth_simplexCode]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert h12, Finset.sum_singleton]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by linarith
  have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  norm_num
  field_simp [hq0, hq1]

/-- Harmonic-number representation of `expectedCoverageDepth (TauCeti.simplexCode F (Fin 2 → F))`
via its MDS parameters `[q + 1, 2, q]_q`. -/
theorem expectedCoverageDepth_simplexCode_fin_two_eq_harmonic (F : Type*) [Field F] [Fintype F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [Nonempty (Projectivization F (Fin 2 → F))] :
    expectedCoverageDepth (TauCeti.simplexCode F (Fin 2 → F)) =
      ((Fintype.card F + 1 : ℕ) : ℝ) *
        ((harmonic (Fintype.card F + 1) : ℝ) - (harmonic (Fintype.card F - 1) : ℝ)) := by
  classical
  have hcard : Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
    rw [card_projectivization_fin]
    simp [Finset.sum_range_succ, add_comm]
  have heq := expectedCoverageDepth_eq_of_isMDS (isMDS_simplexCode_fin_two F)
  rw [TauCeti.finrank_simplexCode, Module.finrank_fin_fun, hcard] at heq
  have hsub : Fintype.card F + 1 - 2 = Fintype.card F - 1 := by omega
  rwa [hsub] at heq

/-- Unconditional proof that the `2`-dimensional projective simplex code attains
`optCoverageDepth F (q + 1) 2` for every finite field `F` (`k = 2` case of the Section 3
conjecture). -/
theorem expectedCoverageDepth_simplexCode_fin_two_eq_opt (F : Type*) [Field F] [Finite F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [Nonempty (Projectivization F (Fin 2 → F))] :
    expectedCoverageDepth (TauCeti.simplexCode F (Fin 2 → F)) =
      optCoverageDepth F (Fintype.card (Projectivization F (Fin 2 → F))) 2 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let e : Fin (Fintype.card (Projectivization F (Fin 2 → F))) ≃
      Projectivization F (Fin 2 → F) :=
    (Fintype.equivFin (Projectivization F (Fin 2 → F))).symm
  let C' := reindex (TauCeti.simplexCode F (Fin 2 → F)) e
  have hdim : Module.finrank F C' = 2 := by
    rw [(isPermutationEquivalent_reindex _ e).finrank_eq, TauCeti.finrank_simplexCode,
      Module.finrank_fin_fun]
  have hmds : IsMDS C' := (TauCeti.isMDS_reindex_iff _ e).mpr (isMDS_simplexCode_fin_two F)
  have hcard : Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
    rw [card_projectivization_fin]
    simp [Finset.sum_range_succ, add_comm]
  have h2le : 2 ≤ Fintype.card (Projectivization F (Fin 2 → F)) := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [← expectedCoverageDepth_reindex (TauCeti.simplexCode F (Fin 2 → F)) e,
    optCoverageDepth_eq_mds_bound_of_exists_isMDS h2le ⟨C', hdim, hmds⟩,
    expectedCoverageDepth_eq_of_isMDS hmds, Fintype.card_fin, hdim]

/-- Unconditional `k = 2` instance of `simplexOptimalCoverageDepthConjectureFor`. -/
theorem simplexOptimalCoverageDepthConjectureFor_fin_two (F : Type*) [Field F] [Finite F]
    [Fintype (Projectivization F (Fin 2 → F))]
    [Nonempty (Projectivization F (Fin 2 → F))] :
    simplexOptimalCoverageDepthConjectureFor F 2 :=
  (simplexOptimalCoverageDepthConjectureFor_iff F 2).mpr
    (expectedCoverageDepth_simplexCode_fin_two_eq_opt F)

/-- Any `2`-dimensional linear code of length `q + 1` over `F` achieves optimal coverage depth
`optCoverageDepth F (q + 1) 2` (equivalently, matches `TauCeti.simplexCode F (Fin 2 → F)`) if
and only if it is MDS. -/
theorem expectedCoverageDepth_eq_simplexCode_fin_two_iff_isMDS (F : Type*) [Field F]
    [DecidableEq F] [Finite F] [Fintype (Projectivization F (Fin 2 → F))]
    [Nonempty (Projectivization F (Fin 2 → F))]
    {C : LinearCode F (Fin (Fintype.card (Projectivization F (Fin 2 → F))))}
    (hdim : Module.finrank F C = 2) :
    expectedCoverageDepth C = expectedCoverageDepth (TauCeti.simplexCode F (Fin 2 → F)) ↔
      IsMDS C := by
  let _ : Fintype F := Fintype.ofFinite F
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hcard : Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
    rw [card_projectivization_fin]
    simp [Finset.sum_range_succ, add_comm]
  rw [expectedCoverageDepth_simplexCode_fin_two_eq_harmonic, ← hcard]
  have hsub : Fintype.card (Projectivization F (Fin 2 → F)) - 2 = Fintype.card F - 1 := by omega
  simpa [Fintype.card_fin, hdim, hsub] using
    (expectedCoverageDepth_eq_mds_lower_bound_iff_isMDS (C := C) hC)

end LowDimensionOptimality

end Papers.arxiv_2603_06489
