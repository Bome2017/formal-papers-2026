module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Karthik, Peter J. Cameron, Krishnan
   Paramasivam, "On modular balanced partition designs", arXiv:2607.18087,
   https://arxiv.org/abs/2607.18087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18087.Defs

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions, Symmetry Transformations, and Lifting for MBPDs

This module formalizes Section 3 (`\label{lemma1}`–Theorem 3.15, lines 300–517) of S. Karthik,
P. J. Cameron, and K. Paramasivam, *On modular balanced partition designs* (`arXiv:2607.18087`),
establishing block-sum subgroup structure, parity and total-sum obstructions, translation and
negation invariance, and the exact lifting criterion for modular balanced partition designs.

## Main declarations

- `Papers.arxiv_2607_18087.IsIntMBPD.sum_ground_eq_sum_rowBlocks`,
  `Papers.arxiv_2607_18087.IsIntMBPD.sum_ground_eq_sum_colBlocks`,
  `Papers.arxiv_2607_18087.IsZModMBPD.sum_univ_eq_sum_rowBlocks`,
  `Papers.arxiv_2607_18087.IsZModMBPD.sum_univ_eq_sum_colBlocks`: Proposition 3.6 total-sum
  identities equating the ground-set sum to the row-block and column-block total sums.
- `Papers.arxiv_2607_18087.IsZModMBPD.image_sum_rowBlocks_eq_zmultiples`,
  `Papers.arxiv_2607_18087.IsZModMBPD.image_sum_colBlocks_eq_zmultiples`,
  `Papers.arxiv_2607_18087.IsZModMBPD.rowSumSubgroup`,
  `Papers.arxiv_2607_18087.IsZModMBPD.colSumSubgroup`: Proposition 3.7 identifying the sets of
  row and column block sums in `ZMod ν` with the cyclic subgroups `⟨λ⟩` of order `κ` and `⟨κ⟩` of
  order `λ`.
- `Papers.arxiv_2607_18087.IsIntMBPD.kappa_mod_two_eq_lambda_mod_two`,
  `Papers.arxiv_2607_18087.IsZModMBPD.kappa_mod_two_eq_lambda_mod_two`: Theorem 3.8 showing that
  `κ ≡ λ (mod 2)` in every `(ν, κ, λ)`-MBPD.
- `Papers.arxiv_2607_18087.not_exists_isIntMBPD_of_mod_four_eq_two`,
  `Papers.arxiv_2607_18087.not_exists_isZModMBPD_of_mod_four_eq_two`: Corollary 3.9 ruling out
  all `(ν, κ, λ)`-MBPDs when `ν ≡ 2 (mod 4)`.
- `Papers.arxiv_2607_18087.IsIntMBPD.sum_ground_emod`,
  `Papers.arxiv_2607_18087.IsZModMBPD.sum_univ_eq`: Theorem 3.10 determining the ground-set sum
  modulo `ν` (`ν / 2` for even `ν`, and `0` for odd `ν`).
- `Papers.arxiv_2607_18087.erratum_cor311_counterexample`,
  `Papers.arxiv_2607_18087.IsIntMBPD.two_dvd_sum_ground_of_four_dvd`,
  `Papers.arxiv_2607_18087.IsIntMBPD.sum_ground_mod_four_of_mod_eight_eq_four`,
  `Papers.arxiv_2607_18087.IsIntMBPD.four_dvd_sum_ground_of_eight_dvd`: Corollary 3.11
  counterexample on `{0, 2, 4, 8}` (`ν = 4`) and sharp mod-2 / mod-4 / mod-8 divisibility.
- `Papers.arxiv_2607_18087.not_exists_isIntMBPD_of_neg_invariant_zero_notMem`: Corollary 3.12
  ruling out integer MBPDs on finite negation-invariant sets excluding `0`.
- `Papers.arxiv_2607_18087.IsIntMBPD.shift`, `Papers.arxiv_2607_18087.IsIntMBPD.neg`:
  Theorem 3.13 and Corollary 3.14 establishing invariance under integer translations and negation.
- `Papers.arxiv_2607_18087.IsZModMBPD.lift_of_odd_of_coprime`,
  `Papers.arxiv_2607_18087.IsZModMBPD.lift_iff_odd_and_coprime`,
  `Papers.arxiv_2607_18087.erratum_thm315_even_alpha_impossible`,
  `Papers.arxiv_2607_18087.erratum_thm315_literal_noncoprime_fails`,
  `Papers.arxiv_2607_18087.erratum_thm315_example33_even_alpha_fails`,
  `Papers.arxiv_2607_18087.exists_isZModMBPD_mul_of_odd`: Theorem 3.15 counterexamples, exact
  `Odd α ∧ Nat.Coprime α κ` lifting criterion, and odd-order existential construction.

## Source correspondence

- `main.tex` (`arXiv:2607.18087`), Section 3:
  - Proposition 3.6 (`\label{lemma1}`, lines 318–324): `IsIntMBPD.sum_ground_eq_sum_rowBlocks`,
    `IsIntMBPD.sum_ground_eq_sum_colBlocks`, `IsZModMBPD.sum_univ_eq_sum_rowBlocks`,
    `IsZModMBPD.sum_univ_eq_sum_colBlocks`.
  - Proposition 3.7 (`\label{thmim}`, lines 326–331):
    `IsZModMBPD.image_sum_rowBlocks_eq_zmultiples`,
    `IsZModMBPD.image_sum_colBlocks_eq_zmultiples`, `IsZModMBPD.rowSumSubgroup`,
    `IsZModMBPD.colSumSubgroup`.
  - Theorem 3.8 (`\label{thmnew}`, lines 334–350): `IsIntMBPD.kappa_mod_two_eq_lambda_mod_two`,
    `IsZModMBPD.kappa_mod_two_eq_lambda_mod_two`.
  - Corollary 3.9 (`\label{c}`, lines 352–355): `not_exists_isIntMBPD_of_mod_four_eq_two`,
    `not_exists_isZModMBPD_of_mod_four_eq_two`.
  - Theorem 3.10 (`\label{x}`, lines 356–378): `IsIntMBPD.sum_ground_emod`,
    `IsZModMBPD.sum_univ_eq`.
  - Corollary 3.11 (lines 380–385): `erratum_cor311_counterexample`,
    `IsIntMBPD.two_dvd_sum_ground_of_four_dvd`,
    `IsIntMBPD.sum_ground_mod_four_of_mod_eight_eq_four`,
    `IsIntMBPD.four_dvd_sum_ground_of_eight_dvd`.
  - Corollary 3.12 (lines 387–389): `not_exists_isIntMBPD_of_neg_invariant_zero_notMem`.
  - Theorem 3.13 (lines 392–418): `IsIntMBPD.shift`.
  - Corollary 3.14 (lines 419–421): `IsIntMBPD.neg`.
  - Theorem 3.15 (lines 429–516): `IsZModMBPD.lift_of_odd_of_coprime`,
    `IsZModMBPD.lift_iff_odd_and_coprime`, `erratum_thm315_even_alpha_impossible`,
    `erratum_thm315_literal_noncoprime_fails`, `erratum_thm315_example33_even_alpha_fails`,
    `exists_isZModMBPD_mul_of_odd`.

## Formalization Notes

- **Corollary 3.11 (`main.tex` lines 380–385)**: The stated conclusion `∑_{x ∈ X} x ≡ 0 (mod 4)`
  under `ν ≡ 0 (mod 4)` does not hold when `ν ≡ 4 (mod 8)`, because `ν / 2 ≡ 2 (mod 4)` rather
  than `0 (mod 4)`. For example, `X = {0, 2, 4, 8}` admits a `(4, 2, 2)`-MBPD with ground sum
  `14 ≡ 2 (mod 4)` (`erratum_cor311_counterexample`). The sharp conclusions are
  `∑_{x ∈ X} x ≡ 0 (mod 2)` whenever `4 ∣ ν`, `∑_{x ∈ X} x ≡ 2 (mod 4)` whenever `ν ≡ 4 (mod 8)`,
  and `∑_{x ∈ X} x ≡ 0 (mod 4)` whenever `8 ∣ ν`.
- **Theorem 3.15 (`main.tex` lines 429–516)**: The unconditioned existence claim for `(αν, κ, αλ)`
  fails when `ν` is odd and `α` is even (e.g., `(9, 3, 3)` with `α = 2` yields `(18, 3, 6)`,
  impossible by Theorem 3.8 since `3 ≢ 6 (mod 2)`), and the paper's explicit lifting construction
  produces `(αν, κ, αλ)`-MBPDs if and only if `Odd α ∧ Nat.Coprime α κ` (failing e.g. for
  `(9, 3, 3)` with `α = 3` and `(16, 4, 4)` with `α = 2`). When `Odd ν` and `Odd α`, an
  `(αν, κ, αλ)`-MBPD always exists via the odd-order subgroup magic rectangle construction
  without requiring `Nat.Coprime α κ` (`exists_isZModMBPD_mul_of_odd`).
-/

public section

open Finset

namespace Papers.arxiv_2607_18087

/-! ### Proposition 3.6 & Proposition 3.7: Total Sums and Block-Sum Subgroups -/

section BlockSumsAndSubgroups

/-- Proposition 3.6 (`\label{lemma1}`, row total sum): in an integer `(ν, κ, λ)`-MBPD, the sum
of all elements of `X` equals the total sum `∑_{A ∈ 𝒜} ∑_{a ∈ A} a`. -/
theorem IsIntMBPD.sum_ground_eq_sum_rowBlocks {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ x ∈ X, x) = ∑ A ∈ 𝒜, ∑ a ∈ A, a := by
  rw [← h.biUnion_rowBlocks, Finset.sum_biUnion h.pairwiseDisjoint_rowBlocks]
  rfl

/-- Proposition 3.6 (`\label{lemma1}`, column total sum): in an integer `(ν, κ, λ)`-MBPD, the sum
of all elements of `X` equals the total sum `∑_{B ∈ ℬ} ∑_{b ∈ B} b`. -/
theorem IsIntMBPD.sum_ground_eq_sum_colBlocks {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ x ∈ X, x) = ∑ B ∈ ℬ, ∑ b ∈ B, b := by
  rw [← h.biUnion_colBlocks, Finset.sum_biUnion h.pairwiseDisjoint_colBlocks]
  rfl

/-- Proposition 3.6 (`\label{lemma1}`, row vs column total sum): in an integer `(ν, κ, λ)`-MBPD,
the row-block total sum equals the column-block total sum. -/
theorem IsIntMBPD.sum_rowBlocks_eq_sum_colBlocks {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ A ∈ 𝒜, ∑ a ∈ A, a) = ∑ B ∈ ℬ, ∑ b ∈ B, b :=
  h.sum_ground_eq_sum_rowBlocks.symm.trans h.sum_ground_eq_sum_colBlocks

/-- Proposition 3.6 (`\label{lemma1}`, modular row total sum): in a `(ν, κ, λ)`-MBPD over
`ZMod ν`, the sum of all elements of `ZMod ν` equals `∑_{A ∈ 𝒜} ∑_{a ∈ A} a`. -/
theorem IsZModMBPD.sum_univ_eq_sum_rowBlocks {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    (∑ x : ZMod ν, x) = ∑ A ∈ 𝒜, ∑ a ∈ A, a := by
  dsimp only
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
  rw [← h.biUnion_rowBlocks, Finset.sum_biUnion h.pairwiseDisjoint_rowBlocks]
  rfl

/-- Proposition 3.6 (`\label{lemma1}`, modular column total sum): in a `(ν, κ, λ)`-MBPD over
`ZMod ν`, the sum of all elements of `ZMod ν` equals `∑_{B ∈ ℬ} ∑_{b ∈ B} b`. -/
theorem IsZModMBPD.sum_univ_eq_sum_colBlocks {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    (∑ x : ZMod ν, x) = ∑ B ∈ ℬ, ∑ b ∈ B, b := by
  dsimp only
  let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
  rw [← h.biUnion_colBlocks, Finset.sum_biUnion h.pairwiseDisjoint_colBlocks]
  rfl

/-- Proposition 3.6 (`\label{lemma1}`, modular row vs column total sum): in a `(ν, κ, λ)`-MBPD
over `ZMod ν`, the row-block total sum equals the column-block total sum. -/
theorem IsZModMBPD.sum_rowBlocks_eq_sum_colBlocks {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    (∑ A ∈ 𝒜, ∑ a ∈ A, a) = ∑ B ∈ ℬ, ∑ b ∈ B, b :=
  h.sum_univ_eq_sum_rowBlocks.symm.trans h.sum_univ_eq_sum_colBlocks

private lemma exists_nat_lt_succ_int_eq_add_mul {m : ℕ} (hm : 0 < m) (M : ℤ) :
    ∃ r < m, ∃ q : ℤ, ((r + 1 : ℕ) : ℤ) = M + (m : ℤ) * q := by
  have hm_int : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hnn : 0 ≤ (M - 1) % (m : ℤ) := Int.emod_nonneg (M - 1) hm_int.ne'
  have hlt : (M - 1) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos (M - 1) hm_int
  have hcast : (((M - 1) % (m : ℤ)).toNat : ℤ) = (M - 1) % (m : ℤ) := Int.toNat_of_nonneg hnn
  refine ⟨((M - 1) % (m : ℤ)).toNat, by rw [← Int.ofNat_lt, hcast]; exact hlt,
    -((M - 1) / (m : ℤ)), ?_⟩
  have hdiv := Int.mul_ediv_add_emod (M - 1) (m : ℤ)
  push_cast
  rw [hcast]
  linarith

private lemma set_image_range_mul_eq_zmultiples {ν m n : ℕ} (hν : ν = m * n) (hm : 0 < m)
    (hn : 0 < n) :
    ((Finset.range m).image (fun i ↦ (((i + 1) * n : ℕ) : ZMod ν)) : Set (ZMod ν)) =
      (AddSubgroup.zmultiples (n : ZMod ν) : Set (ZMod ν)) := by
  have : NeZero ν := ⟨by rw [hν]; exact (Nat.mul_pos hm hn).ne'⟩
  ext x
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, SetLike.mem_coe,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨((i + 1 : ℕ) : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨r, hr, q, hidx⟩ := exists_nat_lt_succ_int_eq_add_mul hm z
    refine ⟨r, hr, ?_⟩
    have hmn0 : (m : ℤ) • (n : ZMod ν) = 0 := by
      have h0 : ((m * n : ℕ) : ZMod ν) = 0 := by rw [← hν, ZMod.natCast_self]
      rwa [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul]
    calc (((r + 1) * n : ℕ) : ZMod ν)
        = ((r + 1 : ℕ) : ℤ) • (n : ZMod ν) := by
            rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
      _ = (z + (m : ℤ) * q) • (n : ZMod ν) := by rw [hidx]
      _ = z • (n : ZMod ν) + q • ((m : ℤ) • (n : ZMod ν)) := by
            rw [add_zsmul, mul_comm (m : ℤ), mul_zsmul]
      _ = z • (n : ZMod ν) := by rw [hmn0, smul_zero, add_zero]

/-- Proposition 3.7 (`\label{thmim}`, row-sum subgroup): in a `(ν, κ, λ)`-MBPD over `ZMod ν`, the
set of row block sums coincides with the cyclic subgroup `⟨λ⟩ ≤ ZMod ν`. -/
theorem IsZModMBPD.image_sum_rowBlocks_eq_zmultiples {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    (𝒜.image (fun A ↦ ∑ a ∈ A, a) : Set (ZMod ν)) =
      (AddSubgroup.zmultiples (lam : ZMod ν) : Set (ZMod ν)) := by
  rw [h.image_sum_rowBlocks]
  exact set_image_range_mul_eq_zmultiples h.nu_eq h.pos_kappa h.pos_lambda

/-- Proposition 3.7 (`\label{thmim}`, column-sum subgroup): in a `(ν, κ, λ)`-MBPD over `ZMod ν`,
the set of column block sums coincides with the cyclic subgroup `⟨κ⟩ ≤ ZMod ν`. -/
theorem IsZModMBPD.image_sum_colBlocks_eq_zmultiples {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    (ℬ.image (fun B ↦ ∑ b ∈ B, b) : Set (ZMod ν)) =
      (AddSubgroup.zmultiples (κ : ZMod ν) : Set (ZMod ν)) := by
  rw [h.image_sum_colBlocks]
  exact set_image_range_mul_eq_zmultiples (h.nu_eq.trans (Nat.mul_comm κ lam))
    h.pos_lambda h.pos_kappa

/-- Proposition 3.7 (`\label{thmim}`, order of `⟨λ⟩`): in a `(ν, κ, λ)`-MBPD over `ZMod ν`, the
cyclic subgroup `⟨λ⟩` has order `κ`. -/
theorem IsZModMBPD.natCard_zmultiples_lambda {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    Nat.card (AddSubgroup.zmultiples (lam : ZMod ν)) = κ := by
  have hν := h.nu_eq
  subst hν
  exact Additive.natCard_zmultiples_zmod_mul_right h.pos_kappa h.pos_lambda

/-- Proposition 3.7 (`\label{thmim}`, order of `⟨κ⟩`): in a `(ν, κ, λ)`-MBPD over `ZMod ν`, the
cyclic subgroup `⟨κ⟩` has order `λ`. -/
theorem IsZModMBPD.natCard_zmultiples_kappa {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    Nat.card (AddSubgroup.zmultiples (κ : ZMod ν)) = lam := by
  have hν := h.nu_eq
  subst hν
  exact Additive.natCard_zmultiples_zmod_mul_left h.pos_kappa h.pos_lambda

private def zmodBlockSumSubgroup {ν : ℕ} (ℱ : Finset (Finset (ZMod ν))) (g : ZMod ν)
    (heq : (ℱ.image (fun A ↦ ∑ a ∈ A, a) : Set (ZMod ν)) =
      (AddSubgroup.zmultiples g : Set (ZMod ν))) : AddSubgroup (ZMod ν) where
  carrier := (ℱ.image (fun A ↦ ∑ a ∈ A, a) : Set (ZMod ν))
  zero_mem' := by rw [heq]; exact SetLike.mem_coe.mpr (AddSubgroup.zmultiples g).zero_mem
  add_mem' {a b} ha hb := by
    rw [heq] at ha hb ⊢
    exact SetLike.mem_coe.mpr
      ((AddSubgroup.zmultiples g).add_mem (SetLike.mem_coe.mp ha) (SetLike.mem_coe.mp hb))
  neg_mem' {a} ha := by
    rw [heq] at ha ⊢
    exact SetLike.mem_coe.mpr ((AddSubgroup.zmultiples g).neg_mem (SetLike.mem_coe.mp ha))

/-- The row-block sum set `Ω_𝒜` as an additive subgroup of `ZMod ν` (Proposition 3.7). -/
def IsZModMBPD.rowSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) : AddSubgroup (ZMod ν) :=
  zmodBlockSumSubgroup 𝒜 (lam : ZMod ν) h.image_sum_rowBlocks_eq_zmultiples

@[simp]
lemma IsZModMBPD.mem_rowSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) {x : ZMod ν} :
    x ∈ h.rowSumSubgroup ↔ x ∈ 𝒜.image (fun A ↦ ∑ a ∈ A, a) := by
  rfl

/-- Proposition 3.7: `h.rowSumSubgroup` equals `AddSubgroup.zmultiples (lam : ZMod ν)`. -/
theorem IsZModMBPD.rowSumSubgroup_eq_zmultiples {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    h.rowSumSubgroup = AddSubgroup.zmultiples (lam : ZMod ν) :=
  SetLike.ext' h.image_sum_rowBlocks_eq_zmultiples

/-- Proposition 3.7: `h.rowSumSubgroup` has cardinality `κ`. -/
theorem IsZModMBPD.natCard_rowSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    Nat.card h.rowSumSubgroup = κ := by
  rw [h.rowSumSubgroup_eq_zmultiples, h.natCard_zmultiples_lambda]

/-- The column-block sum set `Ω_ℬ` as an additive subgroup of `ZMod ν` (Proposition 3.7). -/
def IsZModMBPD.colSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) : AddSubgroup (ZMod ν) :=
  zmodBlockSumSubgroup ℬ (κ : ZMod ν) h.image_sum_colBlocks_eq_zmultiples

@[simp]
lemma IsZModMBPD.mem_colSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) {x : ZMod ν} :
    x ∈ h.colSumSubgroup ↔ x ∈ ℬ.image (fun B ↦ ∑ b ∈ B, b) := by
  rfl

/-- Proposition 3.7: `h.colSumSubgroup` equals `AddSubgroup.zmultiples (κ : ZMod ν)`. -/
theorem IsZModMBPD.colSumSubgroup_eq_zmultiples {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    h.colSumSubgroup = AddSubgroup.zmultiples (κ : ZMod ν) :=
  SetLike.ext' h.image_sum_colBlocks_eq_zmultiples

/-- Proposition 3.7: `h.colSumSubgroup` has cardinality `λ`. -/
theorem IsZModMBPD.natCard_colSumSubgroup {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    Nat.card h.colSumSubgroup = lam := by
  rw [h.colSumSubgroup_eq_zmultiples, h.natCard_zmultiples_kappa]

private lemma injOn_range_mul_emod {ν κ lam : ℕ} (hν : ν = κ * lam) (hlam : 0 < lam) :
    Set.InjOn (fun i : ℕ ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) (Finset.range κ) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  suffices hle : ∀ a b : ℕ, a < κ → b < κ → a ≤ b →
      (((a + 1) * lam : ℕ) : ℤ) % (ν : ℤ) = (((b + 1) * lam : ℕ) : ℤ) % (ν : ℤ) → a = b by
    rcases le_total i₁ i₂ with h12 | h21
    · exact hle i₁ i₂ hi₁ hi₂ h12 heq
    · exact (hle i₂ i₁ hi₂ hi₁ h21 heq.symm).symm
  intro a b ha hb hab heq'
  have hdvd : (ν : ℤ) ∣ (((b + 1) * lam : ℕ) : ℤ) - (((a + 1) * lam : ℕ) : ℤ) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq'.symm)
  have hsub : (((b + 1) * lam : ℕ) : ℤ) - (((a + 1) * lam : ℕ) : ℤ) =
      (((b - a) * lam : ℕ) : ℤ) := by
    have : (b - a) + (a + 1) = b + 1 := by omega
    rw [← this, Nat.add_mul]
    push_cast
    ring
  rw [hsub, hν, Int.ofNat_dvd] at hdvd
  have hzero : b - a = 0 :=
    Nat.eq_zero_of_dvd_of_lt ((Nat.mul_dvd_mul_iff_right hlam).mp hdvd) (by omega)
  omega

private lemma injOn_range_mul_zmod {ν m n : ℕ} (hν : ν = m * n) (hm : 0 < m) (hn : 0 < n) :
    Set.InjOn (fun i : ℕ ↦ (((i + 1) * n : ℕ) : ZMod ν)) (Finset.range m) := by
  have : NeZero ν := ⟨by rw [hν]; exact (Nat.mul_pos hm hn).ne'⟩
  intro i₁ hi₁ i₂ hi₂ heq
  apply injOn_range_mul_emod hν hn hi₁ hi₂
  simpa only [ZMod.val_natCast, Int.natCast_emod] using
    congrArg (fun z : ZMod ν ↦ (z.val : ℤ)) heq

/-- In a `(ν, κ, λ)`-MBPD over `ZMod ν`, the `κ` row blocks have pairwise distinct sums. -/
theorem IsZModMBPD.card_image_sum_rowBlocks {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    #(𝒜.image (fun A ↦ ∑ a ∈ A, a)) = κ := by
  rw [h.image_sum_rowBlocks,
    Finset.card_image_of_injOn (injOn_range_mul_zmod h.nu_eq h.pos_kappa h.pos_lambda),
    Finset.card_range]

/-- In a `(ν, κ, λ)`-MBPD over `ZMod ν`, the `λ` column blocks have pairwise distinct sums. -/
theorem IsZModMBPD.card_image_sum_colBlocks {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    #(ℬ.image (fun B ↦ ∑ b ∈ B, b)) = lam := by
  rw [h.image_sum_colBlocks,
    Finset.card_image_of_injOn
      (injOn_range_mul_zmod (h.nu_eq.trans (Nat.mul_comm κ lam)) h.pos_lambda h.pos_kappa),
    Finset.card_range]

end BlockSumsAndSubgroups

/-! ### Theorem 3.8 – Corollary 3.12: Parity, Total Sum, Mod-4/Mod-8, and Symmetric Sets -/

section ParityAndTotalSum

private lemma two_mul_sum_range_succ (κ : ℕ) :
    2 * (∑ i ∈ Finset.range κ, (i + 1)) = κ * (κ + 1) := by
  induction κ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma sum_range_succ_mul (κ lam : ℕ) :
    (∑ i ∈ Finset.range κ, (i + 1)) * lam = κ * lam * (κ + 1) / 2 := by
  have h := two_mul_sum_range_succ κ
  have h2 : 2 * ((∑ i ∈ Finset.range κ, (i + 1)) * lam) = κ * lam * (κ + 1) := by
    calc 2 * ((∑ i ∈ Finset.range κ, (i + 1)) * lam)
        = (2 * ∑ i ∈ Finset.range κ, (i + 1)) * lam := by ring
      _ = κ * (κ + 1) * lam := by rw [h]
      _ = κ * lam * (κ + 1) := by ring
  omega

private lemma sum_emod {α : Type*} (s : Finset α) (f : α → ℤ) (n : ℤ) :
    (∑ x ∈ s, f x) % n = (∑ x ∈ s, f x % n) % n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, ih, Int.add_emod_emod]

private lemma sum_blocks_emod_eq_triangular {ν m n : ℕ} (hν : ν = m * n) (hn : 0 < n)
    {ℱ : Finset (Finset ℤ)} (hcard : #ℱ = m)
    (himg : ℱ.image (fun F ↦ (∑ x ∈ F, x) % (ν : ℤ)) =
      (Finset.range m).image (fun i ↦ (((i + 1) * n : ℕ) : ℤ) % (ν : ℤ))) :
    (∑ F ∈ ℱ, ∑ x ∈ F, x) % (ν : ℤ) = ((m * n * (m + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) := by
  classical
  have hinj_range := injOn_range_mul_emod hν hn
  have hcard_img : #(ℱ.image (fun F ↦ (∑ x ∈ F, x) % (ν : ℤ))) = #ℱ := by
    rw [himg, Finset.card_image_of_injOn hinj_range, Finset.card_range, hcard]
  have hinj_F : Set.InjOn (fun F ↦ (∑ x ∈ F, x) % (ν : ℤ)) ℱ :=
    Finset.card_image_iff.mp hcard_img
  have hsum_eq : ∑ F ∈ ℱ, (∑ x ∈ F, x) % (ν : ℤ) =
      ∑ i ∈ Finset.range m, (((i + 1) * n : ℕ) : ℤ) % (ν : ℤ) := by
    have h1 := Finset.sum_image (f := id) (g := fun F ↦ (∑ x ∈ F, x) % (ν : ℤ)) hinj_F
    have h2 := Finset.sum_image (f := id)
      (g := fun i ↦ (((i + 1) * n : ℕ) : ℤ) % (ν : ℤ)) hinj_range
    simp only [id_eq] at h1 h2
    rw [← h1, himg, h2]
  calc (∑ F ∈ ℱ, ∑ x ∈ F, x) % (ν : ℤ)
      = (∑ F ∈ ℱ, (∑ x ∈ F, x) % (ν : ℤ)) % (ν : ℤ) := sum_emod ℱ _ (ν : ℤ)
    _ = (∑ i ∈ Finset.range m, (((i + 1) * n : ℕ) : ℤ) % (ν : ℤ)) % (ν : ℤ) := by rw [hsum_eq]
    _ = (∑ i ∈ Finset.range m, (((i + 1) * n : ℕ) : ℤ)) % (ν : ℤ) :=
        (sum_emod (Finset.range m) _ (ν : ℤ)).symm
    _ = (((∑ i ∈ Finset.range m, (i + 1)) * n : ℕ) : ℤ) % (ν : ℤ) := by
        congr 1; push_cast; rw [← Finset.sum_mul]
    _ = ((m * n * (m + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) := by rw [sum_range_succ_mul]

/-- Theorem 3.8 (`\label{thmnew}`, row triangular congruence): in an integer `(ν, κ, λ)`-MBPD,
`∑_{x ∈ X} x ≡ κλ(κ + 1)/2 (mod ν)`. -/
theorem IsIntMBPD.sum_ground_emod_eq_row_triangular {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ x ∈ X, x) % (ν : ℤ) = ((κ * lam * (κ + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) := by
  rw [h.sum_ground_eq_sum_rowBlocks]
  exact sum_blocks_emod_eq_triangular h.nu_eq h.pos_lambda h.card_rowBlocks h.image_sum_rowBlocks

/-- Theorem 3.8 (`\label{thmnew}`, column triangular congruence): in an integer `(ν, κ, λ)`-MBPD,
`∑_{x ∈ X} x ≡ κλ(λ + 1)/2 (mod ν)`. -/
theorem IsIntMBPD.sum_ground_emod_eq_col_triangular {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ x ∈ X, x) % (ν : ℤ) = ((κ * lam * (lam + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) := by
  rw [h.sum_ground_eq_sum_colBlocks,
    sum_blocks_emod_eq_triangular (h.nu_eq.trans (Nat.mul_comm κ lam))
      h.pos_kappa h.card_colBlocks h.image_sum_colBlocks,
    Nat.mul_comm lam κ]

/-- Theorem 3.8 (`\label{thmnew}`, integer case): in every integer `(ν, κ, λ)`-MBPD, `κ` and `λ`
have the same parity (`κ % 2 = lam % 2`). -/
theorem IsIntMBPD.kappa_mod_two_eq_lambda_mod_two {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    κ % 2 = lam % 2 := by
  have heq : ((κ * lam * (κ + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) =
      ((κ * lam * (lam + 1) / 2 : ℕ) : ℤ) % (ν : ℤ) :=
    h.sum_ground_emod_eq_row_triangular.symm.trans h.sum_ground_emod_eq_col_triangular
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
  rw [h.nu_eq] at hq
  have h2κ : 2 * (κ * lam * (κ + 1) / 2) = κ * lam * (κ + 1) := by
    have := two_mul_sum_range_succ κ
    rw [← sum_range_succ_mul]
    calc 2 * ((∑ i ∈ Finset.range κ, (i + 1)) * lam)
        = (2 * ∑ i ∈ Finset.range κ, (i + 1)) * lam := by ring
      _ = κ * lam * (κ + 1) := by rw [this]; ring
  have h2lam : 2 * (κ * lam * (lam + 1) / 2) = κ * lam * (lam + 1) := by
    have := two_mul_sum_range_succ lam
    rw [Nat.mul_comm κ lam, ← sum_range_succ_mul]
    calc 2 * ((∑ j ∈ Finset.range lam, (j + 1)) * κ)
        = (2 * ∑ j ∈ Finset.range lam, (j + 1)) * κ := by ring
      _ = lam * κ * (lam + 1) := by rw [this]; ring
  have hdiff : ((κ : ℤ) * (lam : ℤ)) * ((κ : ℤ) - (lam : ℤ)) =
      ((κ : ℤ) * (lam : ℤ)) * (2 * q) := by
    calc ((κ : ℤ) * (lam : ℤ)) * ((κ : ℤ) - (lam : ℤ))
        = ((κ * lam * (κ + 1) : ℕ) : ℤ) - ((κ * lam * (lam + 1) : ℕ) : ℤ) := by push_cast; ring
      _ = ((2 * (κ * lam * (κ + 1) / 2) : ℕ) : ℤ) - ((2 * (κ * lam * (lam + 1) / 2) : ℕ) : ℤ) := by
            rw [h2κ, h2lam]
      _ = 2 * (((κ * lam * (κ + 1) / 2 : ℕ) : ℤ) - ((κ * lam * (lam + 1) / 2 : ℕ) : ℤ)) := by
            push_cast; ring
      _ = ((κ : ℤ) * (lam : ℤ)) * (2 * q) := by rw [hq]; push_cast; ring
  have hne : (κ : ℤ) * (lam : ℤ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr h.pos_kappa.ne') (Nat.cast_ne_zero.mpr h.pos_lambda.ne')
  have hsub : (κ : ℤ) - (lam : ℤ) = 2 * q := mul_left_cancel₀ hne hdiff
  omega

/-- Theorem 3.8 (`\label{thmnew}`, modular case): in every `(ν, κ, λ)`-MBPD over `ZMod ν`, `κ`
and `λ` have the same parity (`κ % 2 = lam % 2`). -/
theorem IsZModMBPD.kappa_mod_two_eq_lambda_mod_two {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    κ % 2 = lam % 2 := by
  have hint := h.toIntMBPD; dsimp only at hint; exact hint.kappa_mod_two_eq_lambda_mod_two

/-- Corollary 3.9 (`\label{c}`, integer case): no integer `(ν, κ, λ)`-MBPD exists when
`ν ≡ 2 (mod 4)`. -/
theorem not_exists_isIntMBPD_of_mod_four_eq_two {ν : ℕ} (hν : ν % 4 = 2) :
    ¬ ∃ κ lam X 𝒜 ℬ, IsIntMBPD ν κ lam X 𝒜 ℬ := by
  rintro ⟨κ, lam, X, 𝒜, ℬ, h⟩
  have hpar := h.kappa_mod_two_eq_lambda_mod_two
  have hmul := h.nu_eq
  rcases Nat.even_or_odd κ with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨b, rfl⟩ := Nat.even_iff.mpr (by omega : lam % 2 = 0)
    have : (a + a) * (b + b) = 4 * (a * b) := by ring
    omega
  · obtain ⟨b, rfl⟩ := Nat.odd_iff.mpr (by omega : lam % 2 = 1)
    have : (2 * a + 1) * (2 * b + 1) = 4 * (a * b) + 2 * (a + b) + 1 := by ring
    omega

/-- Corollary 3.9 (`\label{c}`, modular case): no `(ν, κ, λ)`-MBPD over `ZMod ν` exists when
`ν ≡ 2 (mod 4)`. -/
theorem not_exists_isZModMBPD_of_mod_four_eq_two {ν : ℕ} (hν : ν % 4 = 2) :
    ¬ ∃ κ lam 𝒜 ℬ, IsZModMBPD ν κ lam 𝒜 ℬ := by
  rintro ⟨κ, lam, 𝒜, ℬ, h⟩
  have hint := h.toIntMBPD; dsimp only at hint
  exact not_exists_isIntMBPD_of_mod_four_eq_two hν ⟨κ, lam, _, _, _, hint⟩

/-- Theorem 3.10 (`\label{x}`, integer case): in an integer `(ν, κ, λ)`-MBPD, `∑_{x ∈ X} x` is
congruent to `ν / 2` modulo `ν` when `ν` is even, and `0` modulo `ν` when `ν` is odd. -/
theorem IsIntMBPD.sum_ground_emod {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    (∑ x ∈ X, x) % (ν : ℤ) = if Even ν then ((ν / 2 : ℕ) : ℤ) else 0 := by
  rw [h.sum_ground_emod_eq_row_triangular]
  have hpar := h.kappa_mod_two_eq_lambda_mod_two
  have hmul := h.nu_eq
  have hpos := h.pos_nu
  split_ifs with heven
  · have hκ_even : Even κ := by
      rcases Nat.even_or_odd κ with hk | ⟨a, rfl⟩
      · exact hk
      · obtain ⟨b, rfl⟩ := Nat.odd_iff.mpr (by omega : lam % 2 = 1)
        obtain ⟨c, hc⟩ := heven
        have : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
        omega
    obtain ⟨a, rfl⟩ := hκ_even
    obtain ⟨b, rfl⟩ := Nat.even_iff.mpr (by omega : lam % 2 = 0)
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun ha0 ↦ by subst ha0; omega)
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 ↦ by subst hb0; omega)
    have hdiv_nu : (a + a) * (b + b) / 2 = 2 * a * b := by
      rw [show (a + a) * (b + b) = 2 * (2 * a * b) by ring, Nat.mul_div_cancel_left _ (by decide)]
    have htri : (a + a) * (b + b) * (a + a + 1) / 2 = 2 * a * b + (a + a) * (b + b) * a := by
      rw [show (a + a) * (b + b) * (a + a + 1) = 2 * (2 * a * b + (a + a) * (b + b) * a) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    have hlt : 2 * (a : ℤ) * (b : ℤ) < ((a : ℤ) + (a : ℤ)) * ((b : ℤ) + (b : ℤ)) := by
      have hab : (0 : ℤ) < (a : ℤ) * (b : ℤ) :=
        mul_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr hb_pos)
      linarith [show ((a : ℤ) + (a : ℤ)) * ((b : ℤ) + (b : ℤ)) = 4 * ((a : ℤ) * (b : ℤ)) by ring]
    rw [hmul, hdiv_nu, htri]; push_cast; rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) hlt
  · have hodd : Odd ν := Nat.not_even_iff_odd.mp heven
    have hκ_odd : Odd κ := by
      rcases Nat.even_or_odd κ with ⟨a, rfl⟩ | hk
      · obtain ⟨c, hc⟩ := hodd
        have : (a + a) * lam = 2 * (a * lam) := by ring
        omega
      · exact hk
    obtain ⟨a, rfl⟩ := hκ_odd
    have htri : (2 * a + 1) * lam * (2 * a + 1 + 1) / 2 = ((2 * a + 1) * lam) * (a + 1) := by
      rw [show (2 * a + 1) * lam * (2 * a + 1 + 1) = 2 * (((2 * a + 1) * lam) * (a + 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
    rw [hmul, htri]; push_cast; exact Int.mul_emod_right _ _

/-- Theorem 3.10 (`\label{x}`, modular case): in a `(ν, κ, λ)`-MBPD over `ZMod ν`, the sum of
all elements of `ZMod ν` equals `ν / 2` when `ν` is even, and `0` when `ν` is odd. -/
theorem IsZModMBPD.sum_univ_eq {ν κ lam : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    let _ : Fintype (ZMod ν) := @ZMod.fintype ν h.neZero_nu
    (∑ x : ZMod ν, x) = if Even ν then ((ν / 2 : ℕ) : ZMod ν) else 0 := by
  dsimp only; have : NeZero ν := h.neZero_nu
  split_ifs with heven
  · exact Additive.sum_univ_zmod_of_even heven
  · exact Additive.sum_univ_zmod_of_odd (Nat.not_even_iff_odd.mp heven)

private lemma pairwiseDisjoint_iff_forall {α : Type*} (ℱ : Finset (Finset α)) :
    (ℱ : Set (Finset α)).PairwiseDisjoint id ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Disjoint A B := by
  simp only [Set.PairwiseDisjoint, Set.Pairwise, mem_coe, Function.onFun, id_eq]

/-- **Erratum E1 (Corollary 3.11 counterexample)**: `X = {0, 2, 4, 8}` with `𝒜 = {{2, 4}, {8, 0}}`
and `ℬ = {{2, 8}, {4, 0}}` is a valid `(4, 2, 2)` integer MBPD with `4 % 4 = 0`, yet
`∑_{x ∈ X} x = 14 ≡ 2 ≢ 0 (mod 4)`. -/
theorem erratum_cor311_counterexample :
    IsIntMBPD 4 2 2 {0, 2, 4, 8} {{2, 4}, {8, 0}} {{2, 8}, {4, 0}} ∧
      4 % 4 = 0 ∧
      (∑ x ∈ ({0, 2, 4, 8} : Finset ℤ), x) % 4 ≠ 0 := by
  rw [isIntMBPD_def]
  refine ⟨⟨by omega, by omega, rfl, by decide, by decide, by decide, ?_, by decide, by decide,
    by decide, by decide, ?_, by decide, by decide, by decide⟩, rfl, by decide⟩
  · rw [pairwiseDisjoint_iff_forall]; decide
  · rw [pairwiseDisjoint_iff_forall]; decide

/-- Sharp Corollary 3.11 (mod-4 residue): whenever `4 ∣ ν`, `∑_{x ∈ X} x ≡ ν / 2 (mod 4)`. -/
theorem IsIntMBPD.sum_ground_emod_four_of_four_dvd {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (h4 : 4 ∣ ν) :
    (∑ x ∈ X, x) % 4 = ((ν / 2 : ℕ) : ℤ) % 4 := by
  have heven : Even ν := Nat.even_iff.mpr (by omega)
  have hsum := h.sum_ground_emod
  simp only [heven, ↓reduceIte] at hsum
  obtain ⟨k, rfl⟩ := h4
  have hmod : ((∑ x ∈ X, x) % ((4 * k : ℕ) : ℤ)) % 4 = (∑ x ∈ X, x) % 4 := by
    push_cast; exact Int.emod_emod_of_dvd (∑ x ∈ X, x) (dvd_mul_right 4 (k : ℤ))
  rw [← hmod, hsum]

/-- Sharp Corollary 3.11 (mod-2 repair): whenever `4 ∣ ν`, `2 ∣ ∑_{x ∈ X} x`. -/
theorem IsIntMBPD.two_dvd_sum_ground_of_four_dvd {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (h4 : 4 ∣ ν) :
    (2 : ℤ) ∣ ∑ x ∈ X, x := by
  have hmod := h.sum_ground_emod_four_of_four_dvd h4
  obtain ⟨k, rfl⟩ := h4
  have hdiv : 4 * k / 2 = 2 * k := by omega
  rw [hdiv] at hmod; omega

/-- Sharp Corollary 3.11 (`ν ≡ 4 (mod 8)` case): whenever `ν % 8 = 4`, `∑_{x ∈ X} x ≡ 2 (mod 4)`. -/
theorem IsIntMBPD.sum_ground_mod_four_of_mod_eight_eq_four {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (h8 : ν % 8 = 4) :
    (∑ x ∈ X, x) % 4 = 2 := by
  have hmod := h.sum_ground_emod_four_of_four_dvd (by omega : 4 ∣ ν); omega

/-- Sharp Corollary 3.11 (`8 ∣ ν` repair): whenever `8 ∣ ν`, `4 ∣ ∑_{x ∈ X} x`. -/
theorem IsIntMBPD.four_dvd_sum_ground_of_eight_dvd {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (h8 : 8 ∣ ν) :
    (4 : ℤ) ∣ ∑ x ∈ X, x := by
  have hmod := h.sum_ground_emod_four_of_four_dvd (dvd_trans (by decide : 4 ∣ 8) h8)
  obtain ⟨k, rfl⟩ := h8
  have hdiv : 8 * k / 2 = 4 * k := by omega
  rw [hdiv] at hmod; omega

/-- Corollary 3.12: no integer `(ν, κ, λ)`-MBPD exists on a finite negation-invariant set `X ⊂ ℤ`
not containing `0`. -/
theorem not_exists_isIntMBPD_of_neg_invariant_zero_notMem {X : Finset ℤ}
    (hneg : ∀ x ∈ X, -x ∈ X) (hzero : (0 : ℤ) ∉ X) :
    ¬ ∃ ν κ lam 𝒜 ℬ, IsIntMBPD ν κ lam X 𝒜 ℬ := by
  rintro ⟨ν, κ, lam, 𝒜, ℬ, h⟩
  have hsum_zero : (∑ x ∈ X, x) = 0 := by
    have hbij : ∑ x ∈ X, (-x) = ∑ x ∈ X, x :=
      Finset.sum_bij (fun x _ ↦ -x) (fun x hx ↦ hneg x hx)
        (fun _ _ _ _ hEq ↦ neg_inj.mp hEq) (fun y hy ↦ ⟨-y, hneg y hy, neg_neg y⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_neg_distrib] at hbij; omega
  have heven_card : Even #X := by
    let Xpos := X.filter (fun x : ℤ ↦ 0 < x)
    let Xneg := X.filter (fun x : ℤ ↦ x < 0)
    have hunion : X = Xpos ∪ Xneg := by
      ext x; simp only [Xpos, Xneg, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun h' ↦ h'.elim And.left And.left⟩
      have hne : x ≠ 0 := fun h0 ↦ hzero (h0 ▸ hx)
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨hx, hgt⟩
    have hdisj : Disjoint Xpos Xneg := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
    have hcard_eq : #Xpos = #Xneg := by
      refine Finset.card_bij (fun x _ ↦ -x)
        (fun x hx ↦ let ⟨hxX, hxp⟩ := Finset.mem_filter.mp hx
          Finset.mem_filter.mpr ⟨hneg x hxX, by omega⟩)
        (fun _ _ _ _ hEq ↦ neg_inj.mp hEq)
        (fun y hy ↦ let ⟨hyX, hyn⟩ := Finset.mem_filter.mp hy
          ⟨-y, Finset.mem_filter.mpr ⟨hneg y hyX, by omega⟩, neg_neg y⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]; exact ⟨#Xpos, by omega⟩
  have heven_nu : Even ν := h.card_ground ▸ heven_card
  have hsum_mod := h.sum_ground_emod
  rw [hsum_zero, Int.zero_emod] at hsum_mod; simp only [heven_nu, ↓reduceIte] at hsum_mod
  have hpos := h.pos_nu; obtain ⟨m, hm⟩ := heven_nu; omega

end ParityAndTotalSum

/-! ### Theorem 3.13 & Corollary 3.14: Translation and Negation Invariance -/

section SymmetryTransformations

private lemma image_finset_injective_of_inj {f : ℤ → ℤ} (hf : Function.Injective f) :
    Function.Injective (fun A : Finset ℤ ↦ A.image f) := by
  intro A₁ A₂ hEq
  ext x
  have hmem : f x ∈ A₁.image f ↔ f x ∈ A₂.image f := by
    change f x ∈ (fun A : Finset ℤ ↦ A.image f) A₁ ↔ f x ∈ (fun A : Finset ℤ ↦ A.image f) A₂
    rw [hEq]
  simp only [Finset.mem_image] at hmem
  exact ⟨fun hx ↦ let ⟨a, ha, hfa⟩ := hmem.mp ⟨x, hx, rfl⟩; hf hfa ▸ ha,
    fun hx ↦ let ⟨a, ha, hfa⟩ := hmem.mpr ⟨x, hx, rfl⟩; hf hfa ▸ ha⟩

private lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a₂, ha₂, hEq⟩ := Finset.mem_image.mp hx₂
  have ha : a₁ = a₂ := hf hEq.symm
  subst ha
  exact Finset.disjoint_left.mp h ha₁ ha₂

private lemma biUnion_image_image {f : ℤ → ℤ} (ℱ : Finset (Finset ℤ)) :
    (ℱ.image (fun A ↦ A.image f)).biUnion id = (ℱ.biUnion id).image f := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨A, hA, y, hyA, rfl⟩
    exact ⟨y, ⟨A, hA, hyA⟩, rfl⟩
  · rintro ⟨y, ⟨A, hA, hyA⟩, rfl⟩
    exact ⟨A, hA, y, hyA, rfl⟩

private lemma image_blocks_props {m k : ℕ} {X : Finset ℤ} {ℱ : Finset (Finset ℤ)}
    (hcard : #ℱ = m) (hmem : ∀ F ∈ ℱ, F ⊆ X ∧ #F = k)
    (hdisj : (ℱ : Set (Finset ℤ)).PairwiseDisjoint id)
    {f : ℤ → ℤ} (hf : Function.Injective f) :
    #(ℱ.image (fun F ↦ F.image f)) = m ∧
      (∀ F' ∈ ℱ.image (fun F ↦ F.image f), F' ⊆ X.image f ∧ #F' = k) ∧
      ((ℱ.image (fun F ↦ F.image f) : Finset (Finset ℤ)) : Set (Finset ℤ)).PairwiseDisjoint id := by
  refine ⟨by rw [Finset.card_image_of_injective _ (image_finset_injective_of_inj hf), hcard],
    ?_, ?_⟩
  · intro F' hF'
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
    exact ⟨Finset.image_subset_image (hmem F hF).1,
      by rw [Finset.card_image_of_injective _ hf, (hmem F hF).2]⟩
  · intro F₁' hF₁' F₂' hF₂' hne
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hF₁'
    obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hF₂'
    exact disjoint_image_of_inj hf (hdisj hF₁ hF₂ (fun hEq ↦ hne (congrArg _ hEq)))

private lemma IsIntMBPD.image_of_injective {ν κ lam : ℕ} {X : Finset ℤ}
    {𝒜 ℬ : Finset (Finset ℤ)} (h : IsIntMBPD ν κ lam X 𝒜 ℬ)
    {f : ℤ → ℤ} (hf : Function.Injective f)
    (hrow : (𝒜.image (fun A ↦ A.image f)).image (fun A' ↦ (∑ a ∈ A', a) % (ν : ℤ)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)))
    (hcol : (ℬ.image (fun B ↦ B.image f)).image (fun B' ↦ (∑ b ∈ B', b) % (ν : ℤ)) =
      (Finset.range lam).image (fun j ↦ (((j + 1) * κ : ℕ) : ℤ) % (ν : ℤ))) :
    IsIntMBPD ν κ lam (X.image f)
      (𝒜.image (fun A ↦ A.image f)) (ℬ.image (fun B ↦ B.image f)) := by
  obtain ⟨hAc, hAm, hAd⟩ := image_blocks_props h.card_rowBlocks
    (fun A hA ↦ ⟨h.subset_ground_of_mem_rowBlocks hA, h.card_block_of_mem_rowBlocks hA⟩)
    h.pairwiseDisjoint_rowBlocks hf
  obtain ⟨hBc, hBm, hBd⟩ := image_blocks_props h.card_colBlocks
    (fun B hB ↦ ⟨h.subset_ground_of_mem_colBlocks hB, h.card_block_of_mem_colBlocks hB⟩)
    h.pairwiseDisjoint_colBlocks hf
  rw [isIntMBPD_def]
  refine ⟨h.pos_kappa, h.pos_lambda, h.nu_eq,
    by rw [Finset.card_image_of_injective _ hf, h.card_ground],
    hAc, hAm, hAd, by rw [biUnion_image_image, h.biUnion_rowBlocks], hrow,
    hBc, hBm, hBd, by rw [biUnion_image_image, h.biUnion_colBlocks], hcol, ?_⟩
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
  have hinter : A.image f ∩ B.image f = (A ∩ B).image f := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hy⟩⟩
      have hEq : y₁ = y₂ := hf hy.symm
      subst hEq
      exact ⟨y₁, ⟨hy₁, hy₂⟩, rfl⟩
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      exact ⟨⟨y, hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
  rw [hinter, Finset.card_image_of_injective _ hf, h.card_inter_eq_one hA hB]

private lemma image_image_sum_emod {ν : ℕ} (ℱ : Finset (Finset ℤ)) {f : ℤ → ℤ}
    (hf : Function.Injective f) (g : ℤ → ℤ)
    (hsum : ∀ F ∈ ℱ, (∑ x ∈ F, f x) % (ν : ℤ) = g ((∑ x ∈ F, x) % (ν : ℤ))) :
    (ℱ.image (fun F ↦ F.image f)).image (fun F' ↦ (∑ x ∈ F', x) % (ν : ℤ)) =
      (ℱ.image (fun F ↦ (∑ x ∈ F, x) % (ν : ℤ))).image g := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨(∑ x ∈ F, x) % (ν : ℤ), ⟨F, hF, rfl⟩,
      by rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy), hsum F hF]⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨F.image f, ⟨F, hF, rfl⟩,
      by rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy), hsum F hF]⟩

private lemma shift_range_mul_image {ν κ lam : ℕ} (hν : ν = κ * lam) (hκ : 0 < κ) (c : ℤ) :
    ((Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ))).image
        (fun r ↦ (r + (lam : ℤ) * c) % (ν : ℤ)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨i', hi', q, hidx⟩ := exists_nat_lt_succ_int_eq_add_mul hκ ((i : ℤ) + 1 + c)
    refine ⟨i', hi', ?_⟩
    push_cast at hidx
    have hdiff : (((i' + 1) * lam : ℕ) : ℤ) - ((((i + 1) * lam : ℕ) : ℤ) + (lam : ℤ) * c) =
        (ν : ℤ) * q := by
      rw [hν]; push_cast; rw [hidx]; ring
    rw [Int.emod_add_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi, q, hidx⟩ := exists_nat_lt_succ_int_eq_add_mul hκ ((i' : ℤ) + 1 - c)
    refine ⟨(((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ), ⟨i, hi, rfl⟩, ?_⟩
    push_cast at hidx
    have hdiff : ((((i + 1) * lam : ℕ) : ℤ) + (lam : ℤ) * c) - (((i' + 1) * lam : ℕ) : ℤ) =
        (ν : ℤ) * q := by
      rw [hν]; push_cast; rw [hidx]; ring
    rw [Int.emod_add_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)

/-- Theorem 3.13: translating every element of an integer `(ν, κ, λ)`-MBPD `(X, 𝒜, ℬ)` by any
integer `c` yields an integer `(ν, κ, λ)`-MBPD. -/
theorem IsIntMBPD.shift {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (h : IsIntMBPD ν κ lam X 𝒜 ℬ) (c : ℤ) :
    IsIntMBPD ν κ lam (X.image (· + c))
      (𝒜.image (fun A ↦ A.image (· + c)))
      (ℬ.image (fun B ↦ B.image (· + c))) := by
  have hinj_c : Function.Injective (fun x : ℤ ↦ x + c) := add_left_injective c
  have hsum : ∀ (ℱ : Finset (Finset ℤ)) (k : ℕ), (∀ F ∈ ℱ, #F = k) →
      ∀ F ∈ ℱ, (∑ x ∈ F, (x + c)) % (ν : ℤ) =
        ((∑ x ∈ F, x) % (ν : ℤ) + (k : ℤ) * c) % (ν : ℤ) :=
    fun ℱ k hk F hF ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, hk F hF, nsmul_eq_mul, Int.emod_add_emod]
  refine h.image_of_injective hinj_c ?_ ?_
  · rw [image_image_sum_emod 𝒜 hinj_c (fun r ↦ (r + (lam : ℤ) * c) % (ν : ℤ))
      (hsum 𝒜 lam fun A hA ↦ h.card_block_of_mem_rowBlocks hA), h.image_sum_rowBlocks]
    exact shift_range_mul_image h.nu_eq h.pos_kappa c
  · rw [image_image_sum_emod ℬ hinj_c (fun r ↦ (r + (κ : ℤ) * c) % (ν : ℤ))
      (hsum ℬ κ fun B hB ↦ h.card_block_of_mem_colBlocks hB), h.image_sum_colBlocks]
    exact shift_range_mul_image (h.nu_eq.trans (Nat.mul_comm κ lam)) h.pos_lambda c

private lemma neg_emod_emod (a n : ℤ) : (-(a % n)) % n = (-a) % n := by
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod a n))
  exact ⟨-k, by linarith⟩

private lemma neg_range_mul_image {ν κ lam : ℕ} (hν : ν = κ * lam) (hκ : 0 < κ) :
    ((Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ))).image
        (fun r ↦ (-r) % (ν : ℤ)) =
      (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ)) := by
  have hstep : ∀ i < κ, ∃ i' < κ,
      (-((((i + 1) * lam : ℕ) : ℤ) % (ν : ℤ))) % (ν : ℤ) =
        (((i' + 1) * lam : ℕ) : ℤ) % (ν : ℤ) := by
    intro i hi
    obtain ⟨i', hi', q, hidx⟩ := exists_nat_lt_succ_int_eq_add_mul hκ (-((i : ℤ) + 1))
    refine ⟨i', hi', ?_⟩
    push_cast at hidx
    have hdiff : (-(((i + 1) * lam : ℕ) : ℤ)) - (((i' + 1) * lam : ℕ) : ℤ) =
        (ν : ℤ) * (-q) := by
      rw [hν]; push_cast; rw [hidx]; ring
    rw [neg_emod_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
  ext z
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨i', hi', hEq⟩ := hstep i hi
    exact ⟨i', hi', hEq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨i', hi', hEq⟩ := hstep i hi
    refine ⟨(((i' + 1) * lam : ℕ) : ℤ) % (ν : ℤ), ⟨i', hi', rfl⟩, ?_⟩
    rw [← hEq, neg_emod_emod, neg_neg, Int.emod_emod]

/-- Corollary 3.14: negating every element of an integer `(ν, κ, λ)`-MBPD `(X, 𝒜, ℬ)` yields an
integer `(ν, κ, λ)`-MBPD on `{-x : x ∈ X}`. -/
theorem IsIntMBPD.neg {ν κ lam : ℕ} {X : Finset ℤ} {𝒜 ℬ : Finset (Finset ℤ)}
    (h : IsIntMBPD ν κ lam X 𝒜 ℬ) :
    IsIntMBPD ν κ lam (X.image Neg.neg)
      (𝒜.image (fun A ↦ A.image Neg.neg))
      (ℬ.image (fun B ↦ B.image Neg.neg)) := by
  have hinj_neg : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  have hsum : ∀ F : Finset ℤ, (∑ x ∈ F, -x) % (ν : ℤ) = (-((∑ x ∈ F, x) % (ν : ℤ))) % (ν : ℤ) :=
    fun F ↦ by rw [Finset.sum_neg_distrib, neg_emod_emod]
  refine h.image_of_injective hinj_neg ?_ ?_
  · rw [image_image_sum_emod 𝒜 hinj_neg (fun r ↦ (-r) % (ν : ℤ)) (fun A _ ↦ hsum A),
      h.image_sum_rowBlocks]
    exact neg_range_mul_image h.nu_eq h.pos_kappa
  · rw [image_image_sum_emod ℬ hinj_neg (fun r ↦ (-r) % (ν : ℤ)) (fun B _ ↦ hsum B),
      h.image_sum_colBlocks]
    exact neg_range_mul_image (h.nu_eq.trans (Nat.mul_comm κ lam)) h.pos_lambda

end SymmetryTransformations

/-! ### Theorem 3.15 & Erratum E2: Lifting Criterion, Counterexamples, and Odd-Order Repair -/

section LiftingCriterion

/-- Canonical lift `(t, y) ↦ (t * ν + y.val : ZMod (α * ν))` used in Theorem 3.15. -/
@[expose] def liftZModElem (α ν : ℕ) (t : Fin α) (y : ZMod ν) : ZMod (α * ν) :=
  ((t.1 * ν + y.val : ℕ) : ZMod (α * ν))

@[simp]
lemma liftZModElem_apply (α ν : ℕ) (t : Fin α) (y : ZMod ν) :
    liftZModElem α ν t y = ((t.1 * ν + y.val : ℕ) : ZMod (α * ν)) := rfl

/-- Lifted row block `A' = {t * ν + y (mod α * ν) : y ∈ A, t ∈ Fin α}`. -/
@[expose] def liftZModRowBlock (α ν : ℕ) (A : Finset (ZMod ν)) :
    Finset (ZMod (α * ν)) :=
  (Finset.univ ×ˢ A).image (fun p ↦ liftZModElem α ν p.1 p.2)

/-- Lifted column block `B'_{B, t} = {t * ν + y (mod α * ν) : y ∈ B}`. -/
@[expose] def liftZModColBlock (α ν : ℕ) (B : Finset (ZMod ν)) (t : Fin α) :
    Finset (ZMod (α * ν)) :=
  B.image (fun y ↦ liftZModElem α ν t y)

/-- Lifted row-block partition `𝒜' = {A' : A ∈ 𝒜}` in `ZMod (α * ν)`. -/
@[expose] def liftZModRowBlocks (α ν : ℕ) (𝒜 : Finset (Finset (ZMod ν))) :
    Finset (Finset (ZMod (α * ν))) :=
  𝒜.image (liftZModRowBlock α ν)

/-- Lifted column-block partition `ℬ' = {B'_{B, t} : B ∈ ℬ, t ∈ Fin α}` in `ZMod (α * ν)`. -/
@[expose] def liftZModColBlocks (α ν : ℕ) (ℬ : Finset (Finset (ZMod ν))) :
    Finset (Finset (ZMod (α * ν))) :=
  (ℬ ×ˢ (Finset.univ : Finset (Fin α))).image (fun p ↦ liftZModColBlock α ν p.1 p.2)

private lemma val_liftZModElem {α ν : ℕ} [NeZero ν] (t : Fin α) (y : ZMod ν) :
    (liftZModElem α ν t y).val = t.1 * ν + y.val := by
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  have : NeZero (α * ν) := ⟨(Nat.mul_pos t.pos hν_pos).ne'⟩
  have hlt : t.1 * ν + y.val < α * ν := by
    calc t.1 * ν + y.val < t.1 * ν + ν := Nat.add_lt_add_left (ZMod.val_lt y) _
      _ = (t.1 + 1) * ν := by rw [Nat.add_one_mul]
      _ ≤ α * ν := Nat.mul_le_mul_right ν t.isLt
  rw [liftZModElem_apply, ZMod.val_natCast_of_lt hlt]

private lemma liftZModElem_injective {α ν : ℕ} [NeZero ν] :
    Function.Injective (fun p : Fin α × ZMod ν ↦ liftZModElem α ν p.1 p.2) := by
  rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ hEq
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  have hval : t₁.1 * ν + y₁.val = t₂.1 * ν + y₂.val := by
    simpa only [val_liftZModElem] using congrArg ZMod.val hEq
  have ht_eq : t₁.1 = t₂.1 := by
    have hdiv := congrArg (· / ν) hval
    rw [Nat.add_comm (t₁.1 * ν), Nat.add_comm (t₂.1 * ν),
      Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt (ZMod.val_lt y₁), zero_add,
      Nat.add_mul_div_right _ _ hν_pos, Nat.div_eq_of_lt (ZMod.val_lt y₂), zero_add] at hdiv
    exact hdiv
  exact Prod.ext (Fin.ext ht_eq)
    (ZMod.val_injective ν (Nat.add_left_cancel (ht_eq ▸ hval)))

private lemma liftZModElem_surjective {α ν : ℕ} [NeZero ν] (hα : 0 < α) (z : ZMod (α * ν)) :
    ∃ p : Fin α × ZMod ν, liftZModElem α ν p.1 p.2 = z := by
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα hν_pos).ne'⟩
  refine ⟨(⟨z.val / ν, Nat.div_lt_of_lt_mul (Nat.mul_comm α ν ▸ ZMod.val_lt z)⟩,
    ((z.val % ν : ℕ) : ZMod ν)), ?_⟩
  apply ZMod.val_injective
  rw [val_liftZModElem, ZMod.val_natCast_of_lt (Nat.mod_lt z.val hν_pos)]
  dsimp only
  rw [Nat.div_add_mod']

private lemma sum_liftZModRowBlock {α ν : ℕ} [NeZero ν] (hα : 0 < α) (A : Finset (ZMod ν)) :
    (∑ z ∈ liftZModRowBlock α ν A, z) =
      ((#A * (α * (α - 1) / 2) * ν : ℕ) : ZMod (α * ν)) +
        (α : ZMod (α * ν)) * (∑ y ∈ A, (y.val : ZMod (α * ν))) := by
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα (Nat.pos_of_ne_zero (NeZero.ne ν))).ne'⟩
  dsimp only [liftZModRowBlock]
  rw [Finset.sum_image (fun p₁ _ p₂ _ hp ↦ liftZModElem_injective hp), Finset.sum_product]
  have hsum_t : (∑ t : Fin α, t.1) = α * (α - 1) / 2 := by
    have h1 : (∑ t : Fin α, t.1) = ∑ i ∈ Finset.range α, i := by
      rw [Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
    have h2 : 2 * (∑ i ∈ Finset.range α, i) = α * (α - 1) := by
      cases α with
      | zero => omega
      | succ k =>
        rw [Finset.sum_range_succ', add_zero]
        simpa [Nat.succ_sub_one, Nat.mul_comm] using two_mul_sum_range_succ k
    omega
  have hinner : ∀ t : Fin α, (∑ y ∈ A, liftZModElem α ν t y) =
      ((#A * t.1 * ν : ℕ) : ZMod (α * ν)) + (∑ y ∈ A, (y.val : ZMod (α * ν))) := by
    intro t
    simp only [liftZModElem_apply, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  calc (∑ t : Fin α, ((#A * t.1 * ν : ℕ) : ZMod (α * ν)))
      = ∑ t : Fin α, (#A : ZMod (α * ν)) * (t.1 : ZMod (α * ν)) * (ν : ZMod (α * ν)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          push_cast; ring
    _ = (#A : ZMod (α * ν)) * (∑ t : Fin α, (t.1 : ZMod (α * ν))) * (ν : ZMod (α * ν)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (#A : ZMod (α * ν)) * ((∑ t : Fin α, t.1 : ℕ) : ZMod (α * ν)) * (ν : ZMod (α * ν)) := by
          rw [Nat.cast_sum]
    _ = ((#A * (α * (α - 1) / 2) * ν : ℕ) : ZMod (α * ν)) := by
          rw [hsum_t]; push_cast; ring

private lemma sum_liftZModColBlock {α ν : ℕ} [NeZero ν] (B : Finset (ZMod ν)) (t : Fin α) :
    (∑ z ∈ liftZModColBlock α ν B t, z) =
      ((#B * t.1 * ν : ℕ) : ZMod (α * ν)) + (∑ y ∈ B, (y.val : ZMod (α * ν))) := by
  dsimp only [liftZModColBlock]
  rw [Finset.sum_image (fun y₁ _ y₂ _ hy ↦
    (Prod.mk.inj (@liftZModElem_injective α ν _ (t, y₁) (t, y₂) hy)).2)]
  simp only [liftZModElem_apply, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

private lemma int_dvd_sub_of_zmod_natCast_eq {n a b : ℕ} (h : (a : ZMod n) = (b : ZMod n)) :
    (n : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  rcases le_total b a with hle | hle
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff b a n).mp h.symm)
    exact ⟨(q : ℤ), by rw [← Int.ofNat_sub hle, hq]; push_cast; ring⟩
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff a b n).mp h)
    refine ⟨-(q : ℤ), ?_⟩
    have hsub : (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) := by ring
    rw [hsub, ← Int.ofNat_sub hle, hq]; push_cast; ring

private lemma liftZModRowBlock_injective {α ν : ℕ} [NeZero α] [NeZero ν] :
    Function.Injective (liftZModRowBlock α ν) := by
  intro A₁ A₂ hEq
  ext y
  have hmem : liftZModElem α ν 0 y ∈ liftZModRowBlock α ν A₁ ↔
      liftZModElem α ν 0 y ∈ liftZModRowBlock α ν A₂ := by rw [hEq]
  simp only [liftZModRowBlock, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and] at hmem
  exact ⟨fun hy₁ ↦ let ⟨p, hp, he⟩ := hmem.mp ⟨(0, y), hy₁, rfl⟩;
      (Prod.mk.inj (liftZModElem_injective he)).2 ▸ hp,
    fun hy₂ ↦ let ⟨p, hp, he⟩ := hmem.mpr ⟨(0, y), hy₂, rfl⟩;
      (Prod.mk.inj (liftZModElem_injective he)).2 ▸ hp⟩

private lemma injOn_liftZModColBlock {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) :
    let _ : NeZero ν := h.neZero_nu
    Set.InjOn (fun p : Finset (ZMod ν) × Fin α ↦ liftZModColBlock α ν p.1 p.2)
      ((ℬ ×ˢ Finset.univ : Finset (Finset (ZMod ν) × Fin α)) :
        Set (Finset (ZMod ν) × Fin α)) := by
  dsimp only
  have : NeZero ν := h.neZero_nu
  rintro ⟨B₁, t₁⟩ hp₁ ⟨B₂, t₂⟩ hp₂ hEq
  have hB₁ : B₁ ∈ ℬ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
  have hB₂ : B₂ ∈ ℬ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (h.card_block_of_mem_colBlocks hB₁ ▸ h.pos_kappa)
  have hmem : liftZModElem α ν t₁ y₀ ∈ liftZModColBlock α ν B₂ t₂ := by
    dsimp only at hEq
    rw [← hEq]
    exact Finset.mem_image_of_mem _ hy₀
  obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_image.mp hmem
  have hpair := Prod.mk.inj (liftZModElem_injective hy_eq)
  have hB_eq : B₁ = B₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (h.pairwiseDisjoint_colBlocks hB₁ hB₂ hne) hy₀ (hpair.2 ▸ hy₂)
  exact Prod.ext hB_eq hpair.1.symm

private lemma sum_liftZModRowBlock_eq_of_odd {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hα : Odd α) {A : Finset (ZMod ν)} (hA : A ∈ 𝒜) {i : ℕ}
    (hi_eq : (∑ y ∈ A, y) = (((i + 1) * lam : ℕ) : ZMod ν)) :
    let _ : NeZero ν := h.neZero_nu
    (∑ z ∈ liftZModRowBlock α ν A, z) = (((i + 1) * (α * lam) : ℕ) : ZMod (α * ν)) := by
  dsimp only
  have : NeZero ν := h.neZero_nu
  have hα_pos : 0 < α := hα.pos
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα_pos h.pos_nu).ne'⟩
  rw [sum_liftZModRowBlock hα_pos A, h.card_block_of_mem_rowBlocks hA]
  obtain ⟨k, hk⟩ := hα
  have hsub : α - 1 = 2 * k := by omega
  have htri : α * (α - 1) / 2 = α * k := by
    rw [show α * (α - 1) = 2 * (α * k) by rw [hsub]; ring, Nat.mul_div_cancel_left _ (by decide)]
  have hzero : ((lam * (α * (α - 1) / 2) * ν : ℕ) : ZMod (α * ν)) = 0 := by
    rw [htri, show lam * (α * k) * ν = (α * ν) * (lam * k) by ring, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  rw [hzero, zero_add]
  have hcast_eq : (((∑ y ∈ A, y.val : ℕ) : ZMod ν)) = (((i + 1) * lam : ℕ) : ZMod ν) := by
    simpa [ZMod.natCast_zmod_val] using hi_eq
  obtain ⟨q, hq⟩ := int_dvd_sub_of_zmod_natCast_eq hcast_eq
  have hmul_cast : ((α : ZMod (α * ν)) * ∑ y ∈ A, (y.val : ZMod (α * ν))) =
      ((α * (∑ y ∈ A, y.val) : ℕ) : ZMod (α * ν)) := by push_cast; rfl
  rw [hmul_cast]
  have hdiff : ((α * (∑ y ∈ A, y.val) : ℕ) : ℤ) - (((i + 1) * (α * lam) : ℕ) : ℤ) =
      ((α * ν : ℕ) : ℤ) * q := by
    have hq' : (∑ y ∈ A, (y.val : ℤ)) - ((i : ℤ) + 1) * (lam : ℤ) = (ν : ℤ) * q := by
      simpa using hq
    push_cast
    calc (α : ℤ) * (∑ y ∈ A, (y.val : ℤ)) - ((i : ℤ) + 1) * ((α : ℤ) * (lam : ℤ))
        = (α : ℤ) * ((∑ y ∈ A, (y.val : ℤ)) - ((i : ℤ) + 1) * (lam : ℤ)) := by ring
      _ = (α : ℤ) * ((ν : ℤ) * q) := by rw [hq']
      _ = (α : ℤ) * (ν : ℤ) * q := by ring
  have hcast_int := congrArg (Int.cast : ℤ → ZMod (α * ν)) hdiff
  simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self, zero_mul,
    sub_eq_zero] using hcast_int

private lemma image_sum_liftZModColBlocks_subset {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hα_pos : 0 < α) :
    let _ : NeZero ν := h.neZero_nu
    (liftZModColBlocks α ν ℬ).image (fun B' ↦ ∑ b ∈ B', b) ⊆
      (Finset.range (α * lam)).image (fun j' ↦ (((j' + 1) * κ : ℕ) : ZMod (α * ν))) := by
  dsimp only
  have : NeZero ν := h.neZero_nu
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα_pos h.pos_nu).ne'⟩
  intro s hs
  obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hs
  dsimp only [liftZModColBlocks] at hB'
  obtain ⟨⟨B, t⟩, hp, rfl⟩ := Finset.mem_image.mp hB'
  have hB : B ∈ ℬ := (Finset.mem_product.mp hp).1
  rw [sum_liftZModColBlock B t, h.card_block_of_mem_colBlocks hB]
  have hsumB_mem : (∑ y ∈ B, y) ∈ ℬ.image (fun B ↦ ∑ y ∈ B, y) := Finset.mem_image_of_mem _ hB
  rw [h.image_sum_colBlocks] at hsumB_mem
  obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hsumB_mem
  have hcast_eq : (((∑ y ∈ B, y.val : ℕ) : ZMod ν)) = (((j + 1) * κ : ℕ) : ZMod ν) := by
    simpa [ZMod.natCast_zmod_val] using hj_eq.symm
  obtain ⟨r, hr⟩ := int_dvd_sub_of_zmod_natCast_eq hcast_eq
  obtain ⟨j', hj', q', hidx⟩ := exists_nat_lt_succ_int_eq_add_mul (Nat.mul_pos hα_pos h.pos_lambda)
    ((j : ℤ) + 1 + (r + (t.1 : ℤ) * (κ : ℤ)) * (lam : ℤ))
  refine Finset.mem_image.mpr ⟨j', Finset.mem_range.mpr hj', ?_⟩
  have hν_eq := h.nu_eq
  push_cast at hidx
  have hdiff : ((κ * t.1 * ν + ∑ y ∈ B, y.val : ℕ) : ℤ) - (((j' + 1) * κ : ℕ) : ℤ) =
      ((α * ν : ℕ) : ℤ) * (-q') := by
    have hr' : (∑ y ∈ B, (y.val : ℤ)) = ((j : ℤ) + 1) * (κ : ℤ) + (ν : ℤ) * r := by
      have hr0 : (∑ y ∈ B, (y.val : ℤ)) - ((j : ℤ) + 1) * (κ : ℤ) = (ν : ℤ) * r := by simpa using hr
      linarith
    push_cast
    rw [hr', hidx, hν_eq]
    push_cast
    ring
  have hcast_int := congrArg (Int.cast : ℤ → ZMod (α * ν)) hdiff
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self, zero_mul,
    sub_eq_zero] at hcast_int
  simpa [Nat.cast_add, Nat.cast_sum] using hcast_int.symm

private lemma injOn_sum_liftZModColBlocks_of_coprime {ν κ lam α : ℕ}
    {𝒜 ℬ : Finset (Finset (ZMod ν))} (h : IsZModMBPD ν κ lam 𝒜 ℬ)
    (hα_pos : 0 < α) (hcop : Nat.Coprime α κ) :
    let _ : NeZero ν := h.neZero_nu
    Set.InjOn (fun B' ↦ ∑ b ∈ B', b) (liftZModColBlocks α ν ℬ : Set (Finset (ZMod (α * ν)))) := by
  dsimp only
  have : NeZero ν := h.neZero_nu
  have hν_pos : 0 < ν := h.pos_nu
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα_pos hν_pos).ne'⟩
  rintro B₁' hB₁' B₂' hB₂' hsum_eq
  have hB₁_mem : B₁' ∈ liftZModColBlocks α ν ℬ := Finset.mem_coe.mp hB₁'
  have hB₂_mem : B₂' ∈ liftZModColBlocks α ν ℬ := Finset.mem_coe.mp hB₂'
  dsimp only [liftZModColBlocks] at hB₁_mem hB₂_mem
  obtain ⟨⟨B₁, t₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hB₁_mem
  obtain ⟨⟨B₂, t₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hB₂_mem
  have hB₁ : B₁ ∈ ℬ := (Finset.mem_product.mp hp₁).1
  have hB₂ : B₂ ∈ ℬ := (Finset.mem_product.mp hp₂).1
  let π : ZMod (α * ν) →+* ZMod ν := ZMod.castHom (dvd_mul_left ν α) (ZMod ν)
  have hπ_sum : ∀ (B : Finset (ZMod ν)) (t : Fin α),
      π (∑ b ∈ liftZModColBlock α ν B t, b) = ∑ y ∈ B, y := by
    intro B t
    dsimp only [liftZModColBlock]
    rw [map_sum, Finset.sum_image (fun y₁ _ y₂ _ hy ↦
      (Prod.mk.inj (@liftZModElem_injective α ν _ (t, y₁) (t, y₂) hy)).2)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [π, liftZModElem]
    rw [map_natCast]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
  dsimp only at hsum_eq
  have hsum_mod : (∑ y ∈ B₁, y) = ∑ y ∈ B₂, y := by
    rw [← hπ_sum B₁ t₁, ← hπ_sum B₂ t₂, hsum_eq]
  have hinj_B : Set.InjOn (fun B ↦ ∑ y ∈ B, y) (ℬ : Set (Finset (ZMod ν))) := by
    refine Finset.card_image_iff.mp ?_
    rw [h.card_image_sum_colBlocks, h.card_colBlocks]
  have hB_eq : B₁ = B₂ := hinj_B hB₁ hB₂ hsum_mod
  subst hB_eq
  rw [sum_liftZModColBlock B₁ t₁, sum_liftZModColBlock B₁ t₂,
    h.card_block_of_mem_colBlocks hB₁] at hsum_eq
  obtain ⟨q, hq⟩ := int_dvd_sub_of_zmod_natCast_eq (add_right_cancel hsum_eq)
  have hdvd_α : (α : ℤ) ∣ (κ : ℤ) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)) := by
    refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hν_pos.ne') ?_⟩
    calc (ν : ℤ) * ((κ : ℤ) * ((t₁.1 : ℤ) - (t₂.1 : ℤ)))
        = ((κ * t₁.1 * ν : ℕ) : ℤ) - ((κ * t₂.1 * ν : ℕ) : ℤ) := by push_cast; ring
      _ = ((α * ν : ℕ) : ℤ) * q := hq
      _ = (ν : ℤ) * ((α : ℤ) * q) := by push_cast; ring
  have hdvd_nat : α ∣ κ * ((t₁.1 : ℤ) - (t₂.1 : ℤ)).natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_α
  have hzero_diff : ((t₁.1 : ℤ) - (t₂.1 : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd_nat)
      (by have := t₁.isLt; have := t₂.isLt; omega)
  rw [Fin.ext (by omega : t₁.1 = t₂.1)]

/-- Sharp Theorem 3.15 (sufficient & exact lifting repair): given any `(ν, κ, λ)`-MBPD `(𝒜, ℬ)`
over `ZMod ν`, an odd multiplier `α`, and `Nat.Coprime α κ`, the paper's explicit lifted block
families `(liftZModRowBlocks α ν 𝒜, liftZModColBlocks α ν ℬ)` form an `(α * ν, κ, α * λ)`-MBPD
over `ZMod (α * ν)`. -/
theorem IsZModMBPD.lift_of_odd_of_coprime {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hα : Odd α) (hcop : Nat.Coprime α κ) :
    IsZModMBPD (α * ν) κ (α * lam) (liftZModRowBlocks α ν 𝒜) (liftZModColBlocks α ν ℬ) := by
  have : NeZero ν := h.neZero_nu
  have hα_pos : 0 < α := hα.pos
  have : NeZero α := ⟨hα_pos.ne'⟩
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα_pos h.pos_nu).ne'⟩
  have hcard_col : #(liftZModColBlocks α ν ℬ) = α * lam := by
    dsimp only [liftZModColBlocks]
    rw [Finset.card_image_of_injOn (injOn_liftZModColBlock h), Finset.card_product,
      h.card_colBlocks, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [isZModMBPD_def]
  refine ⟨h.pos_kappa, Nat.mul_pos hα_pos h.pos_lambda, by rw [h.nu_eq]; ring,
    ?_, ?_, ?_, ?_, ?_, hcard_col, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [liftZModRowBlocks]
    rw [Finset.card_image_of_injective _ liftZModRowBlock_injective, h.card_rowBlocks]
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    dsimp only [liftZModRowBlock]
    rw [Finset.card_image_of_injective _ liftZModElem_injective, Finset.card_product,
      Finset.card_univ, Fintype.card_fin, h.card_block_of_mem_rowBlocks hA]
  · intro A₁' hA₁' A₂' hA₂' hne
    obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hA₁'
    obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hA₂'
    have hneA : A₁ ≠ A₂ := fun hEq ↦ hne (congrArg _ hEq)
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨⟨t₁, y₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨⟨t₂, y₂⟩, hp₂, hp_eq⟩ := Finset.mem_image.mp hz₂
    have hy_eq : y₁ = y₂ := (Prod.mk.inj (liftZModElem_injective hp_eq)).2.symm
    subst hy_eq
    exact Finset.disjoint_left.mp (h.pairwiseDisjoint_rowBlocks hA₁ hA₂ hneA)
      (Finset.mem_product.mp hp₁).2 (Finset.mem_product.mp hp₂).2
  · intro z
    obtain ⟨⟨t, y⟩, rfl⟩ := liftZModElem_surjective hα_pos z
    obtain ⟨A, hA, hyA⟩ := h.exists_mem_rowBlocks y
    exact ⟨liftZModRowBlock α ν A, Finset.mem_image_of_mem _ hA,
      Finset.mem_image.mpr ⟨(t, y), Finset.mem_product.mpr ⟨Finset.mem_univ t, hyA⟩, rfl⟩⟩
  · ext s
    simp only [liftZModRowBlocks, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      have hsumA_mem := Finset.mem_image_of_mem (fun A ↦ ∑ y ∈ A, y) hA
      rw [h.image_sum_rowBlocks] at hsumA_mem
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hsumA_mem
      exact ⟨i, Finset.mem_range.mp hi,
        (sum_liftZModRowBlock_eq_of_odd h hα hA hi_eq.symm).symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hmem : (((i + 1) * lam : ℕ) : ZMod ν) ∈
          (Finset.range κ).image (fun i ↦ (((i + 1) * lam : ℕ) : ZMod ν)) :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
      rw [← h.image_sum_rowBlocks] at hmem
      obtain ⟨A, hA, hi_eq⟩ := Finset.mem_image.mp hmem
      exact ⟨liftZModRowBlock α ν A, ⟨A, hA, rfl⟩,
        sum_liftZModRowBlock_eq_of_odd h hα hA hi_eq⟩
  · intro B' hB'
    dsimp only [liftZModColBlocks] at hB'
    obtain ⟨⟨B, t⟩, hp, rfl⟩ := Finset.mem_image.mp hB'
    have hB : B ∈ ℬ := (Finset.mem_product.mp hp).1
    dsimp only [liftZModColBlock]
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ hy ↦
      (Prod.mk.inj (@liftZModElem_injective α ν _ (t, y₁) (t, y₂) hy)).2),
      h.card_block_of_mem_colBlocks hB]
  · intro B₁' hB₁' B₂' hB₂' hne
    dsimp only [liftZModColBlocks] at hB₁' hB₂'
    obtain ⟨⟨B₁, t₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hB₁'
    obtain ⟨⟨B₂, t₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hB₂'
    have hB₁ : B₁ ∈ ℬ := (Finset.mem_product.mp hp₁).1
    have hB₂ : B₂ ∈ ℬ := (Finset.mem_product.mp hp₂).1
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y₂, hy₂, hy_eq⟩ := Finset.mem_image.mp hz₂
    have hpair := Prod.mk.inj (liftZModElem_injective hy_eq)
    have ht_eq : t₁ = t₂ := hpair.1.symm
    have hy_eq' : y₁ = y₂ := hpair.2.symm
    subst ht_eq; subst hy_eq'
    have hneB : B₁ ≠ B₂ := fun hEq ↦ hne (by subst hEq; rfl)
    exact Finset.disjoint_left.mp (h.pairwiseDisjoint_colBlocks hB₁ hB₂ hneB) hy₁ hy₂
  · intro z
    obtain ⟨⟨t, y⟩, rfl⟩ := liftZModElem_surjective hα_pos z
    obtain ⟨B, hB, hyB⟩ := h.exists_mem_colBlocks y
    exact ⟨liftZModColBlock α ν B t,
      Finset.mem_image.mpr ⟨(B, t), Finset.mem_product.mpr ⟨hB, Finset.mem_univ t⟩, rfl⟩,
      Finset.mem_image_of_mem _ hyB⟩
  · have hcard_lhs : #((liftZModColBlocks α ν ℬ).image (fun B' ↦ ∑ b ∈ B', b)) = α * lam := by
      rw [Finset.card_image_of_injOn (injOn_sum_liftZModColBlocks_of_coprime h hα_pos hcop),
        hcard_col]
    exact Finset.eq_of_subset_of_card_le (image_sum_liftZModColBlocks_subset h hα_pos)
      (by rw [hcard_lhs]; exact Finset.card_image_le.trans (by simp))
  · intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    dsimp only [liftZModColBlocks] at hB'
    obtain ⟨⟨B, t⟩, hp, rfl⟩ := Finset.mem_image.mp hB'
    have hB : B ∈ ℬ := (Finset.mem_product.mp hp).1
    have hinter : liftZModRowBlock α ν A ∩ liftZModColBlock α ν B t =
        (A ∩ B).image (fun y ↦ liftZModElem α ν t y) := by
      ext z
      simp only [liftZModRowBlock, liftZModColBlock, Finset.mem_inter, Finset.mem_image,
        Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨t', y₁⟩, hy₁, rfl⟩, ⟨y₂, hy₂, hy_eq⟩⟩
        have hpair := Prod.mk.inj (liftZModElem_injective hy_eq)
        have ht_eq : t' = t := hpair.1.symm
        have hy_eq' : y₁ = y₂ := hpair.2.symm
        subst ht_eq; subst hy_eq'
        exact ⟨y₁, ⟨hy₁, hy₂⟩, rfl⟩
      · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
        exact ⟨⟨(t, y), hyA, rfl⟩, ⟨y, hyB, rfl⟩⟩
    rw [hinter, Finset.card_image_of_injective _ (fun y₁ y₂ hy ↦
      (Prod.mk.inj (@liftZModElem_injective α ν _ (t, y₁) (t, y₂) hy)).2),
      h.card_inter_eq_one hA hB]

/-- **Erratum E2 (non-coprime failure of the literal lift)**: whenever `0 < α` and
`¬ Nat.Coprime α κ`, the paper's lifted column-block family `liftZModColBlocks α ν ℬ` produces
strictly fewer than `α * λ` distinct column sums and fails `IsZModMBPD (α * ν) κ (α * λ)`. -/
theorem IsZModMBPD.not_lift_of_not_coprime {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hα : 0 < α) (hnot : ¬ Nat.Coprime α κ) :
    Finset.card ((liftZModColBlocks α ν ℬ).image (fun B' ↦ ∑ b ∈ B', b)) < α * lam ∧
      ¬ IsZModMBPD (α * ν) κ (α * lam) (liftZModRowBlocks α ν 𝒜) (liftZModColBlocks α ν ℬ) := by
  have : NeZero ν := h.neZero_nu
  have : NeZero α := ⟨hα.ne'⟩
  have : NeZero (α * ν) := ⟨(Nat.mul_pos hα h.pos_nu).ne'⟩
  set d : ℕ := Nat.gcd α κ
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left κ hα
  have hd_gt_one : 1 < d := by have : d ≠ 1 := hnot; omega
  have hd_dvd_α : d ∣ α := Nat.gcd_dvd_left α κ
  set t₀ : ℕ := α / d
  have ht₀_pos : 0 < t₀ := Nat.div_pos (Nat.le_of_dvd hα hd_dvd_α) hd_pos
  let t₁ : Fin α := ⟨t₀, Nat.div_lt_self hα hd_gt_one⟩
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (h.card_colBlocks ▸ h.pos_lambda)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (h.card_block_of_mem_colBlocks hB₀ ▸ h.pos_kappa)
  let B₀' : Finset (ZMod (α * ν)) := liftZModColBlock α ν B₀ (0 : Fin α)
  let B₁' : Finset (ZMod (α * ν)) := liftZModColBlock α ν B₀ t₁
  have hB₀'_mem : B₀' ∈ liftZModColBlocks α ν ℬ :=
    Finset.mem_image.mpr ⟨(B₀, (0 : Fin α)),
      Finset.mem_product.mpr ⟨hB₀, Finset.mem_univ (0 : Fin α)⟩, rfl⟩
  have hB₁'_mem : B₁' ∈ liftZModColBlocks α ν ℬ :=
    Finset.mem_image.mpr ⟨(B₀, t₁), Finset.mem_product.mpr ⟨hB₀, Finset.mem_univ t₁⟩, rfl⟩
  have hB_ne : B₀' ≠ B₁' := by
    intro hEq
    have hmem : liftZModElem α ν 0 y₀ ∈ B₁' := by
      rw [← hEq]; exact Finset.mem_image_of_mem _ hy₀
    obtain ⟨_, _, hy_eq⟩ := Finset.mem_image.mp hmem
    exact ht₀_pos.ne' (congrArg Fin.val (Prod.mk.inj (liftZModElem_injective hy_eq)).1)
  have hsum_eq : (∑ b ∈ B₀', b) = ∑ b ∈ B₁', b := by
    dsimp only [B₀', B₁']
    rw [sum_liftZModColBlock B₀ 0, sum_liftZModColBlock B₀ t₁, h.card_block_of_mem_colBlocks hB₀]
    simp only [Fin.val_zero, mul_zero, zero_mul, Nat.cast_zero, zero_add]
    obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right α κ
    have hd_mul_t₀ : d * t₀ = α := Nat.mul_div_cancel' hd_dvd_α
    have hmul : κ * t₁.1 * ν = (α * ν) * k' := by
      dsimp only [t₁]
      calc κ * t₀ * ν = (d * k') * t₀ * ν := by rw [hk']
        _ = (d * t₀) * ν * k' := by ring
        _ = (α * ν) * k' := by rw [hd_mul_t₀]
    rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hcard_le : #(liftZModColBlocks α ν ℬ) ≤ α * lam := by
    dsimp only [liftZModColBlocks]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, h.card_colBlocks, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have hnot_inj : ¬ Set.InjOn (fun B' ↦ ∑ b ∈ B', b)
      (liftZModColBlocks α ν ℬ : Set (Finset (ZMod (α * ν)))) :=
    fun hinj ↦ hB_ne (hinj (Finset.mem_coe.mpr hB₀'_mem) (Finset.mem_coe.mpr hB₁'_mem) hsum_eq)
  have hlt : Finset.card ((liftZModColBlocks α ν ℬ).image (fun B' ↦ ∑ b ∈ B', b)) < α * lam := by
    have hne : #((liftZModColBlocks α ν ℬ).image (fun B' ↦ ∑ b ∈ B', b)) ≠
        #(liftZModColBlocks α ν ℬ) :=
      fun heq ↦ hnot_inj (Finset.card_image_iff.mp heq)
    have hle := Finset.card_image_le (s := liftZModColBlocks α ν ℬ) (f := fun B' ↦ ∑ b ∈ B', b)
    omega
  exact ⟨hlt, fun hlift ↦ by have := hlift.card_image_sum_colBlocks; omega⟩

/-- **Complete Characterization of the Theorem 3.15 Lift**: for any `(ν, κ, λ)`-MBPD `(𝒜, ℬ)`
over `ZMod ν` and any `α > 0`, the paper's explicit lift `(liftZModRowBlocks α ν 𝒜,
liftZModColBlocks α ν ℬ)` forms an `(α * ν, κ, α * λ)`-MBPD if and only if
`Odd α ∧ Nat.Coprime α κ`. -/
theorem IsZModMBPD.lift_iff_odd_and_coprime {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hα : 0 < α) :
    IsZModMBPD (α * ν) κ (α * lam) (liftZModRowBlocks α ν 𝒜) (liftZModColBlocks α ν ℬ) ↔
      Odd α ∧ Nat.Coprime α κ := by
  have : NeZero ν := h.neZero_nu
  refine ⟨fun hlift ↦ ?_, fun ⟨hodd, hcop⟩ ↦ h.lift_of_odd_of_coprime hodd hcop⟩
  have hcop : Nat.Coprime α κ := by
    by_contra hnot
    exact (h.not_lift_of_not_coprime hα hnot).2 hlift
  have hodd : Odd α := by
    rcases Nat.even_or_odd α with ⟨a, rfl⟩ | hodd
    · exfalso
      have hpar1 := h.kappa_mod_two_eq_lambda_mod_two
      have hpar2 := hlift.kappa_mod_two_eq_lambda_mod_two
      have hκ_odd : Odd κ := by
        rcases Nat.even_or_odd κ with ⟨b, rfl⟩ | hk
        · have h2 : 2 ∣ Nat.gcd (a + a) (b + b) := Nat.dvd_gcd ⟨a, by ring⟩ ⟨b, by ring⟩
          rw [Nat.Coprime] at hcop
          omega
        · exact hk
      obtain ⟨b, rfl⟩ := hκ_odd
      obtain ⟨c, rfl⟩ := Nat.odd_iff.mpr (by omega : lam % 2 = 1)
      have hmul : (a + a) * (2 * c + 1) = 2 * (a * (2 * c + 1)) := by ring
      omega
    · exact hodd
  exact ⟨hodd, hcop⟩

/-- Row blocks `𝒜 = {{0, 3, 6}, {1, 4, 7}, {2, 5, 8}}` of the `(9, 3, 3)`-MBPD in Example 5.2. -/
@[expose] def example52RowBlocks : Finset (Finset (ZMod 9)) :=
  {{0, 3, 6}, {1, 4, 7}, {2, 5, 8}}

/-- Column blocks `ℬ = {{0, 1, 8}, {3, 4, 5}, {6, 7, 2}}` of the `(9, 3, 3)`-MBPD in Example 5.2. -/
@[expose] def example52ColBlocks : Finset (Finset (ZMod 9)) :=
  {{0, 1, 8}, {3, 4, 5}, {6, 7, 2}}

private def example52Grid : Fin 3 → Fin 3 → ZMod 9
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 6
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 7
  | 2, 0 => 8 | 2, 1 => 5 | 2, 2 => 2

/-- Verification that `(example52RowBlocks, example52ColBlocks)` is a `(9, 3, 3)`-MBPD over
`ZMod 9`. -/
theorem example52_isZModMBPD :
    IsZModMBPD 9 3 3 example52RowBlocks example52ColBlocks := by
  have hrow_eq : example52RowBlocks =
      Finset.univ.image fun i : Fin 3 ↦ Finset.univ.image fun j : Fin 3 ↦ example52Grid i j := by
    decide
  have hcol_eq : example52ColBlocks =
      Finset.univ.image fun j : Fin 3 ↦ Finset.univ.image fun i : Fin 3 ↦ example52Grid i j := by
    decide
  rw [hrow_eq, hcol_eq]
  refine IsZModMBPD.of_grid (by omega) (by omega) rfl example52Grid ?_ ?_ ?_
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      revert h <;> decide
  · decide
  · decide

/-- **Erratum E2 Counterexample 1 (existential failure for even `α`)**: for `(ν, κ, λ) = (9, 3, 3)`
and `α = 2`, a `(9, 3, 3)`-MBPD exists over `ZMod 9`, yet no `(18, 3, 6)`-MBPD exists at all
because `3 ≢ 6 (mod 2)`. -/
theorem erratum_thm315_even_alpha_impossible :
    (∃ 𝒜 ℬ, IsZModMBPD 9 3 3 𝒜 ℬ) ∧
      ¬ ∃ 𝒜' ℬ', IsZModMBPD (2 * 9) 3 (2 * 3) 𝒜' ℬ' := by
  refine ⟨⟨example52RowBlocks, example52ColBlocks, example52_isZModMBPD⟩, ?_⟩
  rintro ⟨𝒜', ℬ', h'⟩
  have hpar := h'.kappa_mod_two_eq_lambda_mod_two
  omega

/-- **Erratum E2 Counterexample 2 (odd `α` without `Nat.Coprime α κ`)**: for the `(9, 3, 3)`-MBPD
of Example 5.2 and odd `α = 3`, `¬ Nat.Coprime 3 3`, the literal lifted column family `ℬ'` has
only `3` distinct column sums `{9, 12, 15}` in `ZMod 27` instead of `9`, and `(𝒜', ℬ')` is not a
`(27, 3, 9)`-MBPD. -/
theorem erratum_thm315_literal_noncoprime_fails :
    IsZModMBPD 9 3 3 example52RowBlocks example52ColBlocks ∧
      Odd 3 ∧ ¬ Nat.Coprime 3 3 ∧
      (liftZModColBlocks 3 9 example52ColBlocks).image (fun B' ↦ ∑ b ∈ B', b) =
        {(9 : ZMod 27), 12, 15} ∧
      #((liftZModColBlocks 3 9 example52ColBlocks).image (fun B' ↦ ∑ b ∈ B', b)) = 3 ∧
      ¬ IsZModMBPD (3 * 9) 3 (3 * 3)
        (liftZModRowBlocks 3 9 example52RowBlocks) (liftZModColBlocks 3 9 example52ColBlocks) := by
  have himg : (liftZModColBlocks 3 9 example52ColBlocks).image (fun B' ↦ ∑ b ∈ B', b) =
      {(9 : ZMod 27), 12, 15} := by
    have h0 : ∀ t : Fin 3, (∑ b ∈ liftZModColBlock 3 9 {0, 1, 8} t, b) = (9 : ZMod 27) :=
      fun t ↦ by rw [sum_liftZModColBlock]; fin_cases t <;> decide
    have h1 : ∀ t : Fin 3, (∑ b ∈ liftZModColBlock 3 9 {3, 4, 5} t, b) = (12 : ZMod 27) :=
      fun t ↦ by rw [sum_liftZModColBlock]; fin_cases t <;> decide
    have h2 : ∀ t : Fin 3, (∑ b ∈ liftZModColBlock 3 9 {6, 7, 2} t, b) = (15 : ZMod 27) :=
      fun t ↦ by rw [sum_liftZModColBlock]; fin_cases t <;> decide
    ext s
    simp only [liftZModColBlocks, example52ColBlocks, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨⟨B, t⟩, hB | hB | hB, rfl⟩, rfl⟩
      · dsimp only at hB ⊢; rw [hB]; exact Or.inl (h0 t)
      · dsimp only at hB ⊢; rw [hB]; exact Or.inr (Or.inl (h1 t))
      · dsimp only at hB ⊢; rw [hB]; exact Or.inr (Or.inr (h2 t))
    · rintro (rfl | rfl | rfl)
      · exact ⟨liftZModColBlock 3 9 {0, 1, 8} 0, ⟨({0, 1, 8}, 0), Or.inl rfl, rfl⟩, h0 0⟩
      · exact ⟨liftZModColBlock 3 9 {3, 4, 5} 0, ⟨({3, 4, 5}, 0), Or.inr (Or.inl rfl), rfl⟩, h1 0⟩
      · exact ⟨liftZModColBlock 3 9 {6, 7, 2} 0,
          ⟨({6, 7, 2}, 0), Or.inr (Or.inr rfl), rfl⟩, h2 0⟩
  refine ⟨example52_isZModMBPD, ⟨1, rfl⟩, by decide, himg, by rw [himg]; decide,
    (example52_isZModMBPD.not_lift_of_not_coprime (by decide) (by decide)).2⟩

/-- **Erratum E2 Counterexample 3 (even `ν`, even `α`)**: for the `(16, 4, 4)`-MBPD of Example 3.3
and `α = 2` (where `(32, 4, 8)` satisfies `4 ≡ 8 (mod 2)`), `¬ Nat.Coprime 2 4`, the literal lifted
column family produces strictly fewer than `8` distinct column sums, and `(𝒜', ℬ')` is not a
`(32, 4, 8)`-MBPD. -/
theorem erratum_thm315_example33_even_alpha_fails :
    ¬ Nat.Coprime 2 4 ∧
      #((liftZModColBlocks 2 16 example33ColBlocks).image (fun B' ↦ ∑ b ∈ B', b)) < 8 ∧
      ¬ IsZModMBPD (2 * 16) 4 (2 * 4)
        (liftZModRowBlocks 2 16 example33RowBlocks)
        (liftZModColBlocks 2 16 example33ColBlocks) := by
  have hfail := example33_isZModMBPD.not_lift_of_not_coprime (α := 2) (by decide) (by decide)
  exact ⟨by decide, hfail.1, hfail.2⟩

private lemma image_fin_mul_eq_range_succ_mul {ν m n : ℕ} (hν : ν = m * n) (hm : 0 < m)
    (hn : 0 < n) :
    (Finset.univ.image (fun i : Fin m ↦ (i.1 : ZMod ν) * (n : ZMod ν))) =
      (Finset.range m).image (fun i ↦ (((i + 1) * n : ℕ) : ZMod ν)) := by
  have : NeZero ν := ⟨by rw [hν]; exact (Nat.mul_pos hm hn).ne'⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi0 : i.1 = 0
    · refine ⟨m - 1, Nat.sub_lt hm zero_lt_one, ?_⟩
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub, ← hν, ZMod.natCast_self, hi0, Nat.cast_zero, zero_mul]
    · refine ⟨i.1 - 1, by have := i.isLt; omega, ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), Nat.cast_mul]
  · rintro ⟨i, hi, rfl⟩
    by_cases him : i + 1 = m
    · exact ⟨⟨0, hm⟩, by simp [him, ← hν]⟩
    · exact ⟨⟨i + 1, by omega⟩, by rw [Nat.cast_mul]⟩

/-- Sharp Theorem 3.15 (odd-order existential repair without coprimality): whenever `(𝒜, ℬ)` is
a `(ν, κ, λ)`-MBPD with `Odd ν` and `Odd α`, there exists an `(α * ν, κ, α * λ)`-MBPD over
`ZMod (α * ν)` (constructed directly via `Additive.oddZModSMR`, without requiring
`Nat.Coprime α κ`). -/
theorem exists_isZModMBPD_mul_of_odd {ν κ lam α : ℕ} {𝒜 ℬ : Finset (Finset (ZMod ν))}
    (h : IsZModMBPD ν κ lam 𝒜 ℬ) (hν_odd : Odd ν) (hα_odd : Odd α) :
    ∃ 𝒜' ℬ', IsZModMBPD (α * ν) κ (α * lam) 𝒜' ℬ' := by
  have hmul : ν = κ * lam := h.nu_eq
  have hκ_odd : Odd κ := by rw [hmul] at hν_odd; exact (Nat.odd_mul.mp hν_odd).1
  have hlam_odd : Odd lam := by rw [hmul] at hν_odd; exact (Nat.odd_mul.mp hν_odd).2
  have hαlam_odd : Odd (α * lam) := hα_odd.mul hlam_odd
  have hsmr := Additive.isSubgroupMagicRectangle_oddZModSMR hκ_odd hαlam_odd
  rw [show α * ν = κ * (α * lam) by rw [hmul]; ring]
  refine ⟨_, _, IsZModMBPD.of_grid hκ_odd.pos hαlam_odd.pos rfl
    (Additive.oddZModSMR κ (α * lam)) hsmr.bijective.injective ?_ ?_⟩
  · simp_rw [Additive.sum_row_oddZModSMR hκ_odd hαlam_odd]
    exact image_fin_mul_eq_range_succ_mul rfl hκ_odd.pos hαlam_odd.pos
  · simp_rw [Additive.sum_col_oddZModSMR hκ_odd hαlam_odd]
    exact image_fin_mul_eq_range_succ_mul (Nat.mul_comm κ (α * lam)) hαlam_odd.pos hκ_odd.pos

end LiftingCriterion

end Papers.arxiv_2607_18087
