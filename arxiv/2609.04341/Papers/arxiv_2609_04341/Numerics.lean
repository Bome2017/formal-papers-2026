module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Áron Juhász, Mihály Weiner,
   "Schatten norms and determinants of linear combinations of matrix tensor powers via virtual
   representations", arXiv:2609.04341, https://arxiv.org/abs/2609.04341. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04341.Complexity
public import Papers.arxiv_2609_04341.JacobiTrudiMaster
public import Papers.arxiv_2609_04341.SymmetricMatrices

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Fin.Basic

/-!
# Exact `3 × 3` size comparisons and virtual cancellation diagnostics

Formalizes Sections 8.1 and 8.3 of `arXiv:2609.04341`:

1. **Exact `3 × 3` size comparison (`tab:size-comparison`, `L903–941`)**: constructs an explicit
   bijection `ActivePartitions 3 n ≃ Σ m, Fin ((n - 3m)/2 + 1)`, proves the closed partition count
   `d3PartitionCount n`, establishes the exact maximum virtual-block order identity
   `maxBlockOrder 3 n = d3TableMaxBlockOrder n = binom(⌈n/2⌉ + 2, 2) * binom(⌊n/2⌋ + 2, 2)`
   (attained already by a nonzero key in `d3AggregatedKeys n`), and verifies all eight rows
   `n ∈ {9, 12, 15, 18, 21, 24, 26, 30}` of Table 1.
2. **Cancellation and numerical stability (`eq:cancellation`, `L1032–1052`)**: defines the
   per-term nonnegative functional `F_{λ,σ}`, signed virtual sum `F_λ`, and virtual cancellation
   indicator `κ_virt(λ) = (∑_σ |F_{λ,σ}|) / |F_λ|`, proves `1 ≤ κ_virt(λ)` whenever `F_λ ≠ 0`,
   derives the explicit two-term `d = 3` formula `(F_+ + F_-) / |F_+ - F_-|`, defines the global
   aggregated `3 × 3` cancellation indicator, proves it is `≥ 1` whenever `X_n ≠ 0`, and proves
   that key aggregation never increases the cancellation numerator.

## Main declarations

* `d3PartitionCount`, `card_activePartitions_fin_three`, `d3PairOrder`, `d3TableMaxBlockOrder`,
  `maxBlockOrder_fin_three_eq_d3TableMaxBlockOrder`, `d3TableMaxBlockOrder_eq_choose`,
  `d3MaxBlockOrder_eq_aggregated_max`, `table_one_size_comparisons`: `tab:size-comparison`.
* `blockTermFunctional`, `blockTermFunctional_nonneg`, `blockSignedFunctional`,
  `blockSignedFunctional_eq_Phi_p_weyl`, `blockSignedFunctional_nonneg`,
  `virtCancellationIndicator`, `one_le_virtCancellationIndicator`,
  `virtCancellationIndicator_fin_three`, `d3AggregatedCancellationIndicator`,
  `one_le_d3AggregatedCancellationIndicator`, `d3AggregatedCancellation_numerator_le_unaggregated`:
  cancellation diagnostics `eq:cancellation`.

## Source correspondence

Corresponds to `final_version.tex`, Section 8.1 (`L903–941`) and
Section 8.3 (`L1032–1052`):
* `\label{tab:size-comparison}`: `card_activePartitions_fin_three`,
  `maxBlockOrder_fin_three_eq_d3TableMaxBlockOrder`, `d3TableMaxBlockOrder_eq_choose`,
  `d3MaxBlockOrder_eq_aggregated_max`, `table_one_size_comparisons`.
* `\label{eq:cancellation}`: `virtCancellationIndicator`, `one_le_virtCancellationIndicator`,
  `virtCancellationIndicator_fin_three`, `d3AggregatedCancellationIndicator`,
  `one_le_d3AggregatedCancellationIndicator`, `d3AggregatedCancellation_numerator_le_unaggregated`.

## Formalization Notes

None.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Kronecker Matrix Nat
open scoped Papers.arxiv_2609_04341

namespace Papers.arxiv_2609_04341

section ExactD3SizeComparison

/-- Closed formula for the number of partitions of `n` with at most `3` parts:
`∑_{m=0}^{⌊n/3⌋} (⌊(n - 3m)/2⌋ + 1)`. -/
def d3PartitionCount (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n / 3 + 1), ((n - 3 * m) / 2 + 1)

private lemma getD_filter_ne_zero_of_three (x₀ x₁ x₂ : ℕ) (h01 : x₁ ≤ x₀) (h12 : x₂ ≤ x₁)
    (i : ℕ) :
    ([x₀, x₁, x₂].filter (· ≠ 0)).getD i 0 = [x₀, x₁, x₂].getD i 0 := by
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      by_cases hx₀ : x₀ = 0
      · subst hx₀; rcases i with _ | _ | _ | i <;> rfl
      · have hfilt : ([x₀, 0, 0].filter (· ≠ 0)) = [x₀] := by simp [hx₀]
        rw [hfilt]; rcases i with _ | _ | _ | i <;> rfl
    · have hx₀ : x₀ ≠ 0 := by omega
      have hfilt : ([x₀, x₁, 0].filter (· ≠ 0)) = [x₀, x₁] := by simp [hx₀, hx₁]
      rw [hfilt]; rcases i with _ | _ | _ | i <;> rfl
  · have hx₁ : x₁ ≠ 0 := by omega
    have hx₀ : x₀ ≠ 0 := by omega
    have hfilt : ([x₀, x₁, x₂].filter (· ≠ 0)) = [x₀, x₁, x₂] := by simp [hx₀, hx₁, hx₂]
    rw [hfilt]

private noncomputable def activePartitionsFinThreeEquiv (n : ℕ) :
    ActivePartitions 3 n ≃ Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1) where
  toFun lam :=
    let μ := YoungDiagram.ofPartition lam.1
    let m := μ.rowLen 2
    let b := μ.rowLen 1 - m
    have hcard : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 = n := by
      have h := YoungDiagram.card_eq_sum_range_rowLen μ lam.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      rw [← h, YoungDiagram.card_ofPartition]
    have h01 := μ.rowLen_anti 0 1 (by omega)
    have h12 := μ.rowLen_anti 1 2 (by omega)
    have hm : m < n / 3 + 1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide)).mpr (by
      dsimp only [m]; omega))
    have hb : b < (n - 3 * m) / 2 + 1 := Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (by decide)).mpr (by dsimp only [m, b]; omega))
    ⟨⟨m, hm⟩, ⟨b, hb⟩⟩
  invFun p :=
    let m := p.1.1
    let b := p.2.1
    let a := n - 3 * m - b
    have hm : 3 * m ≤ n := by
      have h := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.lt_succ_iff.mp p.1.isLt)
      omega
    have hb : 2 * b ≤ n - 3 * m := by
      have h := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.lt_succ_iff.mp p.2.isLt)
      omega
    let l : List ℕ := [a + m, b + m, m]
    have hl_sum : (l : Multiset ℕ).sum = n := by
      have hcoe : (l : Multiset ℕ) = (a + m) ::ₘ (b + m) ::ₘ m ::ₘ 0 := rfl
      rw [hcoe, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero]
      dsimp only [a]
      omega
    let part : n.Partition := Nat.Partition.ofSums n (l : Multiset ℕ) hl_sum
    have hcol : (YoungDiagram.ofPartition part).colLen 0 ≤ 3 := by
      rw [YoungDiagram.colLen_zero_ofPartition]
      change (Multiset.filter (· ≠ 0) (l : Multiset ℕ)).card ≤ 3
      rw [Multiset.filter_coe, Multiset.coe_card]
      exact List.filter_sublist.length_le.trans (by simp [l])
    ⟨part, hcol⟩
  left_inv lam := by
    let μ := YoungDiagram.ofPartition lam.1
    have hcard : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 = n := by
      have h := YoungDiagram.card_eq_sum_range_rowLen μ lam.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      rw [← h, YoungDiagram.card_ofPartition]
    have h01 := μ.rowLen_anti 0 1 (by omega)
    have h12 := μ.rowLen_anti 1 2 (by omega)
    let m := μ.rowLen 2
    let b := μ.rowLen 1 - m
    let a := n - 3 * m - b
    let l : List ℕ := [a + m, b + m, m]
    have hpair : l.Pairwise (· ≥ ·) := by
      dsimp only [l, a, b, m]
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr
        ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;> omega
    have hsort : (Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·) = l.filter (· ≠ 0) := by
      rw [Multiset.filter_coe, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (hpair.filter _)
    refine Subtype.ext (YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective
      (funext fun i ↦ ?_)))
    rw [YoungDiagram.rowLen_ofPartition]
    change ((Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·)).getD i 0 = μ.rowLen i
    rw [hsort, getD_filter_ne_zero_of_three _ _ _ (by dsimp only [a, b, m]; omega) (by omega)]
    match i with
    | 0 => dsimp only [l, List.getD, List.getElem?_cons_zero, Option.getD_some, a, b, m]; omega
    | 1 =>
      dsimp only [l, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, b, m]
      omega
    | 2 => rfl
    | k + 3 =>
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (lam.2.trans (by omega))]
      rfl
  right_inv p := by
    let m := p.1.1
    let b := p.2.1
    let a := n - 3 * m - b
    have hm : 3 * m ≤ n := by
      have h := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.lt_succ_iff.mp p.1.isLt)
      omega
    have hb : 2 * b ≤ n - 3 * m := by
      have h := (Nat.le_div_iff_mul_le (by decide)).mp (Nat.lt_succ_iff.mp p.2.isLt)
      omega
    let l : List ℕ := [a + m, b + m, m]
    have hpair : l.Pairwise (· ≥ ·) := by
      dsimp only [l, a]
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr
        ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;> omega
    have hsort : (Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·) = l.filter (· ≠ 0) := by
      rw [Multiset.filter_coe, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (hpair.filter _)
    have hl_sum : (l : Multiset ℕ).sum = n := by
      have hcoe : (l : Multiset ℕ) = (a + m) ::ₘ (b + m) ::ₘ m ::ₘ 0 := rfl
      rw [hcoe, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero]
      dsimp only [a]
      omega
    have hrow (i : ℕ) : (YoungDiagram.ofPartition (Nat.Partition.ofSums n (l : Multiset ℕ)
        hl_sum)).rowLen i = l.getD i 0 := by
      rw [YoungDiagram.rowLen_ofPartition]
      change ((Multiset.filter (· ≠ 0) (l : Multiset ℕ)).sort (· ≥ ·)).getD i 0 = l.getD i 0
      rw [hsort, getD_filter_ne_zero_of_three _ _ _ (by dsimp only [a]; omega) (by omega)]
    have hm_eq :
        (YoungDiagram.ofPartition (Nat.Partition.ofSums n (l : Multiset ℕ) hl_sum)).rowLen 2 =
          p.1.1 := by
      rw [hrow 2]
      rfl
    refine Sigma.ext (Fin.ext hm_eq) ((Fin.heq_ext_iff
      (by convert congrArg (fun k ↦ (n - 3 * k) / 2 + 1) hm_eq)).mpr ?_)
    dsimp only
    rw [hrow 1, hrow 2]
    dsimp only [l, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    omega

/-- Exact partition count for `d = 3`:
`Fintype.card (ActivePartitions 3 n) = d3PartitionCount n`. -/
theorem card_activePartitions_fin_three (n : ℕ) :
    Fintype.card (ActivePartitions 3 n) = d3PartitionCount n := by
  rw [Fintype.card_congr (activePartitionsFinThreeEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (n - 3 * m) / 2 + 1), d3PartitionCount]

/-- Virtual block order pair `max(binom(a+2,2) binom(b+2,2), [b ≥ 1] binom(a+3,2) binom(b+1,2))`
from `sec:numerics` (`L908–914`). -/
def d3PairOrder (a b : ℕ) : ℕ :=
  max (Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2)
    (if 1 ≤ b then Nat.choose (a + 3) 2 * Nat.choose (b + 1) 2 else 0)

/-- Exact maximum virtual-block order formula for `d = 3` (`L908–914`). -/
def d3TableMaxBlockOrder (n : ℕ) : ℕ :=
  (Finset.range (n / 3 + 1)).sup fun m ↦
    (Finset.range ((n - 3 * m) / 2 + 1)).sup fun b ↦
      d3PairOrder (n - 3 * m - b) b

private theorem sup_jtBlockOrder_fin_three_eq {n : ℕ} (lam : ActivePartitions 3 n) :
    (Finset.univ.sup fun σ : Equiv.Perm
        (Fin ((reducedDiagram 3 (YoungDiagram.ofPartition lam.1)).colLen 0)) ↦
          jtBlockOrder 3 (YoungDiagram.ofPartition lam.1) _ σ) =
      d3PairOrder ((YoungDiagram.ofPartition lam.1).rowLen 0 -
          (YoungDiagram.ofPartition lam.1).rowLen 2)
        ((YoungDiagram.ofPartition lam.1).rowLen 1 -
          (YoungDiagram.ofPartition lam.1).rowLen 2) := by
  let μ := YoungDiagram.ofPartition lam.1
  let ν := reducedDiagram 3 μ
  let a := μ.rowLen 0 - μ.rowLen 2
  let b := μ.rowLen 1 - μ.rowLen 2
  have ha : ν.rowLen 0 = a := by
    rw [rowLen_reducedDiagram μ (by decide), detTwistExp_succ]
  have hb : ν.rowLen 1 = b := by
    rw [rowLen_reducedDiagram μ (by decide), detTwistExp_succ]
  have hcol_le := reducedDiagram_colLen_le 3 μ
  by_cases hb0 : b = 0
  · have hcol1 : ν.colLen 0 ≤ 1 := by
      by_contra hlt
      have hmem := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt))
      omega
    have hle1 : (Finset.univ.sup fun σ : Equiv.Perm (Fin (ν.colLen 0)) ↦ jtBlockOrder 3 μ _ σ) =
        symDim 3 a := by
      have huniq : ∀ σ : Equiv.Perm (Fin (ν.colLen 0)), σ = 1 := fun σ ↦ by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        have hlt := (σ ⟨0, hi⟩).isLt
        omega
      have hsup : (Finset.univ.sup fun σ : Equiv.Perm (Fin (ν.colLen 0)) ↦
          jtBlockOrder 3 μ _ σ) = jtBlockOrder 3 μ (ν.colLen 0) 1 :=
        le_antisymm (Finset.sup_le fun σ _ ↦ by rw [huniq σ])
          (Finset.le_sup (Finset.mem_univ 1))
      rw [hsup, jtBlockOrder_def]
      have hnonneg : ∀ j : Fin (ν.colLen 0), 0 ≤ jacobiTrudiExp ν (ν.colLen 0) 1 j := fun j ↦ by
        simp [jacobiTrudiExp_def]
      rw [ite_eq_left hnonneg]
      rcases Nat.eq_zero_or_pos (ν.colLen 0) with h0 | h1
      · have ha0 : a = 0 := by
          have : ν.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
          omega
        rw [ha0, h0, symDim_def]
        simp [Finset.univ_eq_empty]
      · have hc1 : ν.colLen 0 = 1 := by omega
        have hprod :
            (∏ j : Fin (ν.colLen 0), symDim 3 (jacobiTrudiExp ν (ν.colLen 0) 1 j).toNat) =
              symDim 3 a := by
          let e : Fin (ν.colLen 0) ≃ Fin 1 := finCongr hc1
          rw [Fintype.prod_equiv e _ (fun j ↦ symDim 3 (ν.rowLen j.1)) fun j ↦ by
            congr 1
            rw [jacobiTrudiExp_def]
            have h1j : ((1 : Equiv.Perm (Fin (ν.colLen 0))) j : ℕ) = (j : ℕ) := rfl
            have hej : (e j : ℕ) = (j : ℕ) := rfl
            rw [hej, h1j, sub_add_cancel, Int.toNat_natCast]]
          simp only [Fin.prod_univ_one, Fin.val_zero, ha]
        exact hprod
    have hb_not : ¬(1 ≤ μ.rowLen 1 - μ.rowLen 2) := by omega
    rw [hle1, d3PairOrder, symDim_def, ite_eq_right hb_not]
    change Nat.choose (a + 2) 2 = max (Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2) 0
    rw [hb0, show Nat.choose (0 + 2) 2 = 1 by decide, mul_one, max_eq_left (Nat.zero_le _)]
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
    have hcol2 : ν.colLen 0 = 2 := by
      have h10 : (1, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hge2 : 2 ≤ ν.colLen 0 := Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp h10)
      change ν.colLen 0 ≤ 3 - 1 at hcol_le
      omega
    let e : Equiv.Perm (Fin (ν.colLen 0)) ≃ Equiv.Perm (Fin 2) :=
      Equiv.permCongr (finCongr hcol2)
    have hid :
        jtBlockOrder 3 μ _ (e.symm 1) = Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2 := by
      have h1 : ∀ j : Fin (ν.colLen 0), e.symm 1 j = j := fun j ↦ by simp [e]
      have hnn : ∀ j : Fin (ν.colLen 0), 0 ≤ jacobiTrudiExp ν (ν.colLen 0) (e.symm 1) j :=
        fun j ↦ by simp [jacobiTrudiExp_def, h1]
      rw [jtBlockOrder_def, ite_eq_left hnn]
      rw [Fintype.prod_equiv (finCongr hcol2) _ (fun j : Fin 2 ↦ symDim 3 (ν.rowLen j.1))
        fun j ↦ by
          congr 1
          rw [jacobiTrudiExp_def]
          have h1j : ((e.symm 1 j : Fin (ν.colLen 0)) : ℕ) = (j : ℕ) := congrArg Fin.val (h1 j)
          have hfj : ((finCongr hcol2 j : Fin 2) : ℕ) = (j : ℕ) := rfl
          change (↑(ν.rowLen ↑j) - ↑↑j + ↑↑((e.symm 1) j) : ℤ).toNat =
            ν.rowLen ((finCongr hcol2 j : Fin 2) : ℕ)
          rw [hfj, h1j, sub_add_cancel, Int.toNat_natCast]]
      rw [Fin.prod_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one]
      rw [ha, hb, symDim_def, symDim_def, show a + 3 - 1 = a + 2 by omega,
        show b + 3 - 1 = b + 2 by omega, show (3 : ℕ) - 1 = 2 by decide]
    have hsw :
        jtBlockOrder 3 μ _ (e.symm (Equiv.swap 0 1)) =
          Nat.choose (a + 3) 2 * Nat.choose (b + 1) 2 := by
      let σ := e.symm (Equiv.swap 0 1)
      have h0 : σ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [σ, e, Equiv.permCongr_symm]
      have h1 : σ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [σ, e, Equiv.permCongr_symm]
      have h0_val : (σ ⟨0, by omega⟩ : ℕ) = 1 := congrArg Fin.val h0
      have h1_val : (σ ⟨1, by omega⟩ : ℕ) = 0 := congrArg Fin.val h1
      have hnn : ∀ j : Fin (ν.colLen 0), 0 ≤ jacobiTrudiExp ν (ν.colLen 0) σ j := fun ⟨j, hj⟩ ↦ by
        rw [jacobiTrudiExp_def]
        rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj1
        · have hjz : j = 0 := by omega
          subst hjz
          rw [show (σ ⟨0, hj⟩ : ℕ) = 1 from h0_val]
          omega
        · rw [show (σ ⟨1, hj⟩ : ℕ) = 0 from h1_val, hb]
          omega
        · omega
      rw [jtBlockOrder_def, ite_eq_left hnn]
      rw [Fintype.prod_equiv (finCongr hcol2) _
        (fun j : Fin 2 ↦ symDim 3 (if j = 0 then a + 1 else b - 1)) fun ⟨j, hj⟩ ↦ by
        congr 1
        rw [jacobiTrudiExp_def]
        rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj1
        · have hjz : j = 0 := by omega
          subst hjz
          have hfc : (finCongr hcol2) ⟨0, hj⟩ = (0 : Fin 2) := Fin.ext rfl
          rw [hfc, ite_eq_left rfl, show (σ ⟨0, hj⟩ : ℕ) = 1 from h0_val, ha]
          omega
        · have hfc : (finCongr hcol2) ⟨1, hj⟩ = (1 : Fin 2) := Fin.ext rfl
          rw [hfc, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
            show (σ ⟨1, hj⟩ : ℕ) = 0 from h1_val, hb]
          omega
        · omega]
      rw [Fin.prod_univ_two, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        symDim_def, symDim_def, show a + 1 + 3 - 1 = a + 3 by omega,
        show b - 1 + 3 - 1 = b + 1 by omega, show (3 : ℕ) - 1 = 2 by decide]
    have hsup :
        (Finset.univ.sup fun σ : Equiv.Perm (Fin (ν.colLen 0)) ↦ jtBlockOrder 3 μ _ σ) =
          max (jtBlockOrder 3 μ _ (e.symm 1)) (jtBlockOrder 3 μ _ (e.symm (Equiv.swap 0 1))) := by
      refine le_antisymm (Finset.sup_le fun σ _ ↦ ?_) (max_le (Finset.le_sup (Finset.mem_univ _))
        (Finset.le_sup (Finset.mem_univ _)))
      have h2 : e σ = 1 ∨ e σ = Equiv.swap 0 1 := by
        have hmem : e σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
          rw [← Equiv.Perm.univ_fin_two]; exact Finset.mem_univ _
        simpa using hmem
      rcases h2 with h2 | h2
      · rw [e.eq_symm_apply.mpr h2]; exact le_max_left _ _
      · rw [e.eq_symm_apply.mpr h2]; exact le_max_right _ _
    rw [hsup, hid, hsw, d3PairOrder, ite_eq_left (Nat.succ_le_of_lt hbpos)]

/-- Exact identification of `maxBlockOrder 3 n` with `d3TableMaxBlockOrder n` (`L908–914`). -/
theorem maxBlockOrder_fin_three_eq_d3TableMaxBlockOrder (n : ℕ) :
    maxBlockOrder 3 n = d3TableMaxBlockOrder n := by
  rw [maxBlockOrder_def]
  have h1 :
      (Finset.univ.sup fun lam : ActivePartitions 3 n ↦
          Finset.univ.sup fun σ : Equiv.Perm
              (Fin ((reducedDiagram 3 (YoungDiagram.ofPartition lam.1)).colLen 0)) ↦
            jtBlockOrder 3 (YoungDiagram.ofPartition lam.1) _ σ) =
        Finset.univ.sup fun lam : ActivePartitions 3 n ↦
          d3PairOrder ((YoungDiagram.ofPartition lam.1).rowLen 0 -
              (YoungDiagram.ofPartition lam.1).rowLen 2)
            ((YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2) :=
    Finset.sup_congr rfl fun lam _ ↦ sup_jtBlockOrder_fin_three_eq lam
  rw [h1]
  let eqv := activePartitionsFinThreeEquiv n
  have hsup_eq :
      (Finset.univ.sup fun lam : ActivePartitions 3 n ↦
          d3PairOrder ((YoungDiagram.ofPartition lam.1).rowLen 0 -
              (YoungDiagram.ofPartition lam.1).rowLen 2)
            ((YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2)) =
        Finset.univ.sup fun p : Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1) ↦
          d3PairOrder (n - 3 * p.1.1 - p.2.1) p.2.1 := by
    refine le_antisymm (Finset.sup_le fun lam _ ↦ ?_) (Finset.sup_le fun p _ ↦ ?_)
    · have hle := Finset.le_sup (f := fun p : Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1) ↦
          d3PairOrder (n - 3 * p.1.1 - p.2.1) p.2.1) (Finset.mem_univ (eqv lam))
      have hcard : (YoungDiagram.ofPartition lam.1).rowLen 0 +
          (YoungDiagram.ofPartition lam.1).rowLen 1 +
          (YoungDiagram.ofPartition lam.1).rowLen 2 = n := by
        have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam.1) lam.2
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc
        rw [← hc, YoungDiagram.card_ofPartition]
      have h01 := (YoungDiagram.ofPartition lam.1).rowLen_anti 0 1 (by omega)
      have h12 := (YoungDiagram.ofPartition lam.1).rowLen_anti 1 2 (by omega)
      have hb_eq : (eqv lam).2.1 =
          (YoungDiagram.ofPartition lam.1).rowLen 1 -
            (YoungDiagram.ofPartition lam.1).rowLen 2 := rfl
      have hm_eq : (eqv lam).1.1 = (YoungDiagram.ofPartition lam.1).rowLen 2 := rfl
      have ha_eq : n - 3 * (eqv lam).1.1 - (eqv lam).2.1 =
          (YoungDiagram.ofPartition lam.1).rowLen 0 -
            (YoungDiagram.ofPartition lam.1).rowLen 2 := by
        change n - 3 * (YoungDiagram.ofPartition lam.1).rowLen 2 -
          ((YoungDiagram.ofPartition lam.1).rowLen 1 -
            (YoungDiagram.ofPartition lam.1).rowLen 2) = _
        omega
      rw [show d3PairOrder ((YoungDiagram.ofPartition lam.1).rowLen 0 -
            (YoungDiagram.ofPartition lam.1).rowLen 2)
          ((YoungDiagram.ofPartition lam.1).rowLen 1 -
            (YoungDiagram.ofPartition lam.1).rowLen 2) =
          d3PairOrder (n - 3 * (eqv lam).1.1 - (eqv lam).2.1) (eqv lam).2.1 by
        rw [ha_eq, hb_eq]]
      exact hle
    · have hle := Finset.le_sup (f := fun lam : ActivePartitions 3 n ↦
          d3PairOrder ((YoungDiagram.ofPartition lam.1).rowLen 0 -
              (YoungDiagram.ofPartition lam.1).rowLen 2)
            ((YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2)) (Finset.mem_univ (eqv.symm p))
      have heqp := eqv.apply_symm_apply p
      have hm_eq : (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2 = p.1.1 :=
        congrArg (fun x ↦ x.1.1) heqp
      have hb_eq : (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 1 -
          (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2 = p.2.1 :=
        congrArg (fun x ↦ x.2.1) heqp
      have hcard : (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 0 +
          (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 1 +
          (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2 = n := by
        have hc := YoungDiagram.card_eq_sum_range_rowLen
          (YoungDiagram.ofPartition (eqv.symm p).1) (eqv.symm p).2
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc
        rw [← hc, YoungDiagram.card_ofPartition]
      have h12 := (YoungDiagram.ofPartition (eqv.symm p).1).rowLen_anti 1 2 (by omega)
      have h02 := (YoungDiagram.ofPartition (eqv.symm p).1).rowLen_anti 0 2 (by omega)
      have ha_eq : n - 3 * p.1.1 - p.2.1 =
          (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 0 -
            (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2 := by
        omega
      rw [show d3PairOrder (n - 3 * p.1.1 - p.2.1) p.2.1 =
          d3PairOrder ((YoungDiagram.ofPartition (eqv.symm p).1).rowLen 0 -
              (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2)
            ((YoungDiagram.ofPartition (eqv.symm p).1).rowLen 1 -
              (YoungDiagram.ofPartition (eqv.symm p).1).rowLen 2) by
        rw [ha_eq, hb_eq]]
      exact hle
  rw [hsup_eq, d3TableMaxBlockOrder]
  refine le_antisymm (Finset.sup_le fun ⟨⟨m, hm⟩, ⟨b, hb⟩⟩ _ ↦ ?_)
    (Finset.sup_le fun m hm ↦ Finset.sup_le fun b hb ↦ ?_)
  · have hsub1 : d3PairOrder (n - 3 * m - b) b ≤
        (Finset.range ((n - 3 * m) / 2 + 1)).sup fun b' ↦ d3PairOrder (n - 3 * m - b') b' :=
      Finset.le_sup (f := fun b' : ℕ ↦ d3PairOrder (n - 3 * m - b') b')
        (Finset.mem_range.mpr hb)
    have hsub2 :
        ((Finset.range ((n - 3 * m) / 2 + 1)).sup fun b' ↦ d3PairOrder (n - 3 * m - b') b') ≤
          (Finset.range (n / 3 + 1)).sup fun m' ↦
            (Finset.range ((n - 3 * m') / 2 + 1)).sup fun b' ↦ d3PairOrder (n - 3 * m' - b') b' :=
      Finset.le_sup (f := fun m' : ℕ ↦
        (Finset.range ((n - 3 * m') / 2 + 1)).sup fun b' ↦ d3PairOrder (n - 3 * m' - b') b')
        (Finset.mem_range.mpr hm)
    exact hsub1.trans hsub2
  · have hle := Finset.le_sup (f := fun p : Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1) ↦
        d3PairOrder (n - 3 * p.1.1 - p.2.1) p.2.1)
      (Finset.mem_univ (⟨⟨m, Finset.mem_range.mp hm⟩, ⟨b, Finset.mem_range.mp hb⟩⟩ :
        Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1)))
    exact hle

private lemma pair_mul_le (x y s t : ℕ) (hxy : x + y ≤ s + t) (hst1 : (s : ℤ) - t ≤ 1)
    (hst0 : 0 ≤ (s : ℤ) - t) : x * y ≤ s * t := by
  zify at hxy ⊢
  rcases eq_or_lt_of_le hst0 with heq | hpos
  · have h2 : 4 * ((x : ℤ) * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
    have hs : 4 * ((s : ℤ) * t) = (s + t) ^ 2 := by nlinarith
    have hsum : ((x : ℤ) + y) ^ 2 ≤ ((s : ℤ) + t) ^ 2 := by nlinarith
    linarith
  · have hdiff1 : (s : ℤ) - t = 1 := by omega
    have hodd : ¬Even (s + t) := by
      intro ⟨k, hk⟩; omega
    have hxyd : (x : ℤ) - y ≠ 0 ∨ (x : ℤ) + y < s + t := by
      by_contra hcon
      push Not at hcon
      have heq1 : (x : ℤ) = y := by linarith
      have heq2 : (x : ℤ) + y = s + t := by linarith
      exact hodd ⟨x, by omega⟩
    rcases hxyd with hne | hlt
    · have h1 : 1 ≤ |(x : ℤ) - y| := Int.one_le_abs hne
      have hsq : 1 ≤ ((x : ℤ) - y) ^ 2 := by
        rw [← sq_abs]
        nlinarith
      have hs : 4 * ((s : ℤ) * t) = (s + t) ^ 2 - 1 := by nlinarith
      have h2 : 4 * ((x : ℤ) * y) = (x + y) ^ 2 - ((x : ℤ) - y) ^ 2 := by ring
      have hsum : ((x : ℤ) + y) ^ 2 ≤ ((s : ℤ) + t) ^ 2 := by nlinarith
      linarith
    · have hlt1 : (x : ℤ) + y + 1 ≤ s + t := by omega
      have h2 : 4 * ((x : ℤ) * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
      have hs : 4 * ((s : ℤ) * t) = (s + t) ^ 2 - 1 := by nlinarith
      have hsum : ((x : ℤ) + y) ^ 2 ≤ ((s : ℤ) + t) ^ 2 - 1 := by nlinarith
      linarith

private theorem choose2_mul_choose2_le {u v n : ℕ} (huv : u + v ≤ n) :
    Nat.choose (u + 2) 2 * Nat.choose (v + 2) 2 ≤
      Nat.choose ((n + 1) / 2 + 2) 2 * Nat.choose (n / 2 + 2) 2 := by
  let a := (n + 1) / 2
  let b := n / 2
  have hab : a + b = n := by dsimp only [a, b]; omega
  have hdiff : (a : ℤ) - b ≤ 1 := by dsimp only [a, b]; omega
  have hdiff0 : 0 ≤ (a : ℤ) - b := by dsimp only [a, b]; omega
  have hc (x : ℕ) : 2 * Nat.choose (x + 2) 2 = (x + 2) * (x + 1) := by
    rw [Nat.choose_two_right]
    have heven : Even ((x + 2) * (x + 1)) := by
      rcases Nat.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    obtain ⟨k, hk⟩ := heven
    have hmul : (x + 2) * (x + 2 - 1) = 2 * k := by
      have : x + 2 - 1 = x + 1 := by omega
      rw [this, hk]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide), hk, two_mul]
  have hL : 4 * (Nat.choose (u + 2) 2 * Nat.choose (v + 2) 2) =
      ((u + 2) * (v + 2)) * ((u + 1) * (v + 1)) := by
    calc
      4 * (Nat.choose (u + 2) 2 * Nat.choose (v + 2) 2)
        = (2 * Nat.choose (u + 2) 2) * (2 * Nat.choose (v + 2) 2) := by ring
      _ = ((u + 2) * (u + 1)) * ((v + 2) * (v + 1)) := by rw [hc u, hc v]
      _ = ((u + 2) * (v + 2)) * ((u + 1) * (v + 1)) := by ring
  have hR : 4 * (Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2) =
      ((a + 2) * (b + 2)) * ((a + 1) * (b + 1)) := by
    calc
      4 * (Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2)
        = (2 * Nat.choose (a + 2) 2) * (2 * Nat.choose (b + 2) 2) := by ring
      _ = ((a + 2) * (a + 1)) * ((b + 2) * (b + 1)) := by rw [hc a, hc b]
      _ = ((a + 2) * (b + 2)) * ((a + 1) * (b + 1)) := by ring
  have h4 : 4 * (Nat.choose (u + 2) 2 * Nat.choose (v + 2) 2) ≤
      4 * (Nat.choose (a + 2) 2 * Nat.choose (b + 2) 2) := by
    rw [hL, hR]
    exact Nat.mul_le_mul (pair_mul_le (u + 2) (v + 2) (a + 2) (b + 2) (by omega) (by omega)
        (by omega))
      (pair_mul_le (u + 1) (v + 1) (a + 1) (b + 1) (by omega) (by omega) (by omega))
  exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- Closed binomial form of the `3 × 3` maximum virtual-block order (`L908–914`):
`d3TableMaxBlockOrder n = binom(⌈n/2⌉ + 2, 2) * binom(⌊n/2⌋ + 2, 2)`. -/
theorem d3TableMaxBlockOrder_eq_choose (n : ℕ) :
    d3TableMaxBlockOrder n = Nat.choose ((n + 1) / 2 + 2) 2 * Nat.choose (n / 2 + 2) 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm ↦ Finset.sup_le fun b hb ↦ ?_
    have hm' : m ≤ n / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hb' : b ≤ (n - 3 * m) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have h1 : Nat.choose (n - 3 * m - b + 2) 2 * Nat.choose (b + 2) 2 ≤
        Nat.choose ((n + 1) / 2 + 2) 2 * Nat.choose (n / 2 + 2) 2 :=
      choose2_mul_choose2_le (by omega)
    refine max_le h1 ?_
    split_ifs with hbp
    · have h2 :=
        choose2_mul_choose2_le (u := n - 3 * m - b + 1) (v := b - 1) (n := n) (by omega)
      simpa only [show n - 3 * m - b + 1 + 2 = n - 3 * m - b + 3 by omega,
        show b - 1 + 2 = b + 1 by omega] using h2
    · exact Nat.zero_le _
  · have h1 := Finset.le_sup (f := fun b : ℕ ↦ d3PairOrder (n - 3 * 0 - b) b)
      (Finset.mem_range.mpr (by omega : n / 2 < (n - 3 * 0) / 2 + 1))
    have h2 := Finset.le_sup (f := fun m : ℕ ↦
      (Finset.range ((n - 3 * m) / 2 + 1)).sup fun b ↦ d3PairOrder (n - 3 * m - b) b)
      (Finset.mem_range.mpr (Nat.zero_lt_succ (n / 3)))
    have hle := h1.trans h2
    have ha_eq : n - 3 * 0 - n / 2 = (n + 1) / 2 := by omega
    rw [← ha_eq]
    exact (le_max_left _ _).trans hle

/-- The maximum virtual-block order is already attained by a key in `d3AggregatedKeys n`
with nonzero aggregated weight. -/
theorem d3MaxBlockOrder_eq_aggregated_max (n : ℕ) :
    d3TableMaxBlockOrder n =
      (d3AggregatedKeys n).sup (fun k ↦ symDim 3 k.2.1 * symDim 3 k.2.2) := by
  refine le_antisymm ?_ ?_
  · let p : Σ m : Fin (n / 3 + 1), Fin ((n - 3 * m.1) / 2 + 1) :=
      ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨n / 2, Nat.lt_succ_of_le (by simp)⟩⟩
    let lam := (activePartitionsFinThreeEquiv n).symm p
    have heq := (activePartitionsFinThreeEquiv n).apply_symm_apply p
    have hm_eq : (YoungDiagram.ofPartition lam.1).rowLen 2 = 0 := congrArg (fun x ↦ x.1.1) heq
    have hb_eq : (YoungDiagram.ofPartition lam.1).rowLen 1 -
        (YoungDiagram.ofPartition lam.1).rowLen 2 = n / 2 := congrArg (fun x ↦ x.2.1) heq
    have hcard : (YoungDiagram.ofPartition lam.1).rowLen 0 +
        (YoungDiagram.ofPartition lam.1).rowLen 1 +
        (YoungDiagram.ofPartition lam.1).rowLen 2 = n := by
      have hc := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam.1) lam.2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc
      rw [← hc, YoungDiagram.card_ofPartition]
    have ha_eq : (YoungDiagram.ofPartition lam.1).rowLen 0 -
        (YoungDiagram.ofPartition lam.1).rowLen 2 = (n + 1) / 2 := by omega
    let k0 : ℕ × ℕ × ℕ := (0, (n + 1) / 2, n / 2)
    have hk0_w : 0 < d3AggregatedWeight n 0 ((n + 1) / 2) (n / 2) := by
      rw [d3AggregatedWeight_def]
      refine Finset.sum_pos' (fun lam' _ ↦ ?_) ⟨lam, Finset.mem_univ _, ?_⟩
      · dsimp only
        have hpos : (0 : ℤ) < (spechtDim lam'.1 : ℤ) := Int.natCast_pos.mpr (spechtDim_pos lam'.1)
        have hno : ¬(0 < (YoungDiagram.ofPartition lam'.1).rowLen 1 -
              (YoungDiagram.ofPartition lam'.1).rowLen 2 ∧
            k0 = ((YoungDiagram.ofPartition lam'.1).rowLen 2,
              (YoungDiagram.ofPartition lam'.1).rowLen 0 -
                (YoungDiagram.ofPartition lam'.1).rowLen 2 + 1,
              (YoungDiagram.ofPartition lam'.1).rowLen 1 -
                (YoungDiagram.ofPartition lam'.1).rowLen 2 - 1)) := by
          rintro ⟨hbpos', hkeq⟩
          have h01 := (YoungDiagram.ofPartition lam'.1).rowLen_anti 0 1 (by omega)
          have h12 := (YoungDiagram.ofPartition lam'.1).rowLen_anti 1 2 (by omega)
          have hku := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) hkeq
          have hkv := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) hkeq
          dsimp only [k0] at hku hkv
          omega
        rw [ite_eq_right hno, sub_zero]
        split_ifs <;> omega
      · dsimp only
        have hpos : (0 : ℤ) < (spechtDim lam.1 : ℤ) := Int.natCast_pos.mpr (spechtDim_pos lam.1)
        have hyes : k0 = ((YoungDiagram.ofPartition lam.1).rowLen 2,
            (YoungDiagram.ofPartition lam.1).rowLen 0 -
              (YoungDiagram.ofPartition lam.1).rowLen 2,
            (YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2) := by
          rw [ha_eq, hb_eq, hm_eq]
        have hno : ¬(0 < (YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2 ∧
            k0 = ((YoungDiagram.ofPartition lam.1).rowLen 2,
              (YoungDiagram.ofPartition lam.1).rowLen 0 -
                (YoungDiagram.ofPartition lam.1).rowLen 2 + 1,
              (YoungDiagram.ofPartition lam.1).rowLen 1 -
                (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)) := by
          rintro ⟨_, hkeq⟩
          have hku := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.1) hkeq
          dsimp only [k0] at hku
          omega
        rw [ite_eq_left hyes, ite_eq_right hno, sub_zero]
        exact hpos
    have hk0_mem : k0 ∈ d3AggregatedKeys n := by
      rw [d3AggregatedKeys_def, Finset.mem_filter]
      refine ⟨Finset.mem_biUnion.mpr ⟨lam, Finset.mem_univ _, ?_⟩, hk0_w.ne'⟩
      dsimp only
      rw [ha_eq, hb_eq, hm_eq]
      split_ifs <;> simp [k0]
    have hs1 : symDim 3 ((n + 1) / 2) = Nat.choose ((n + 1) / 2 + 2) 2 := by
      rw [symDim_def, show (n + 1) / 2 + 3 - 1 = (n + 1) / 2 + 2 by omega,
        show (3 : ℕ) - 1 = 2 by decide]
    have hs2 : symDim 3 (n / 2) = Nat.choose (n / 2 + 2) 2 := by
      rw [symDim_def, show n / 2 + 3 - 1 = n / 2 + 2 by omega,
        show (3 : ℕ) - 1 = 2 by decide]
    rw [d3TableMaxBlockOrder_eq_choose, ← hs1, ← hs2]
    exact Finset.le_sup (f := fun k : ℕ × ℕ × ℕ ↦ symDim 3 k.2.1 * symDim 3 k.2.2) hk0_mem
  · refine Finset.sup_le fun k hk ↦ ?_
    have hsum := d3AggregatedKeys_mem_sum_eq hk
    rw [d3TableMaxBlockOrder_eq_choose, symDim_def, symDim_def]
    exact choose2_mul_choose2_le (by omega)

/-- **Table 1 (`tab:size-comparison`, `L917–940`)**: exact verification of full order `3^n`, full
`complex128` byte count `16 * 3^{2n}`, partition count `#(ActivePartitions 3 n)`, and maximum
virtual-block order `maxBlockOrder 3 n` for all eight rows `n ∈ {9, 12, 15, 18, 21, 24, 26, 30}`. -/
theorem table_one_size_comparisons :
    (3 ^ 9 = 19683 ∧ Fintype.card (ActivePartitions 3 9) = 12 ∧ maxBlockOrder 3 9 = 315 ∧
      619 * 10 ^ 7 ≤ 16 * 3 ^ (2 * 9) ∧ 16 * 3 ^ (2 * 9) ≤ 621 * 10 ^ 7) ∧
    (3 ^ 12 = 531441 ∧ Fintype.card (ActivePartitions 3 12) = 19 ∧ maxBlockOrder 3 12 = 784 ∧
      451 * 10 ^ 10 ≤ 16 * 3 ^ (2 * 12) ∧ 16 * 3 ^ (2 * 12) ≤ 453 * 10 ^ 10) ∧
    (3 ^ 15 = 14348907 ∧ Fintype.card (ActivePartitions 3 15) = 27 ∧ maxBlockOrder 3 15 = 1620 ∧
      328 * 10 ^ 13 ≤ 16 * 3 ^ (2 * 15) ∧ 16 * 3 ^ (2 * 15) ≤ 330 * 10 ^ 13) ∧
    (3 ^ 18 = 387420489 ∧ Fintype.card (ActivePartitions 3 18) = 37 ∧ maxBlockOrder 3 18 = 3025 ∧
      239 * 10 ^ 16 ≤ 16 * 3 ^ (2 * 18) ∧ 16 * 3 ^ (2 * 18) ≤ 241 * 10 ^ 16) ∧
    (3 ^ 21 = 10460353203 ∧ Fintype.card (ActivePartitions 3 21) = 48 ∧ maxBlockOrder 3 21 = 5148 ∧
      174 * 10 ^ 19 ≤ 16 * 3 ^ (2 * 21) ∧ 16 * 3 ^ (2 * 21) ≤ 176 * 10 ^ 19) ∧
    (3 ^ 24 = 282429536481 ∧ Fintype.card (ActivePartitions 3 24) = 61 ∧
      maxBlockOrder 3 24 = 8281 ∧
      127 * 10 ^ 22 ≤ 16 * 3 ^ (2 * 24) ∧ 16 * 3 ^ (2 * 24) ≤ 129 * 10 ^ 22) ∧
    (3 ^ 26 = 2541865828329 ∧ Fintype.card (ActivePartitions 3 26) = 70 ∧
      maxBlockOrder 3 26 = 11025 ∧
      102 * 10 ^ 24 ≤ 16 * 3 ^ (2 * 26) ∧ 16 * 3 ^ (2 * 26) ≤ 104 * 10 ^ 24) ∧
    (3 ^ 30 = 205891132094649 ∧ Fintype.card (ActivePartitions 3 30) = 91 ∧
      maxBlockOrder 3 30 = 18496 ∧
      677 * 10 ^ 27 ≤ 16 * 3 ^ (2 * 30) ∧ 16 * 3 ^ (2 * 30) ≤ 679 * 10 ^ 27) := by
  simp only [card_activePartitions_fin_three, maxBlockOrder_fin_three_eq_d3TableMaxBlockOrder,
    d3TableMaxBlockOrder_eq_choose, d3PartitionCount]
  norm_num [Finset.sum_range_succ, Nat.choose_two_right]

end ExactD3SizeComparison

section CancellationDiagnostics

/-- Per-permutation block functional `F_{λ,σ} = ‖∑_i t_i B_{λ,σ}(A_i)‖_p^p` (`L1037–1038`). -/
noncomputable def blockTermFunctional {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) : ℝ :=
  Phi_p A t p (polyRep_isPolynomialRep (BPolyRep d lam r σ))

/-- Definitional expansion of `blockTermFunctional`. -/
theorem blockTermFunctional_def {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    blockTermFunctional A t p lam r σ =
      Phi_p A t p (polyRep_isPolynomialRep (BPolyRep d lam r σ)) :=
  (rfl)

/-- Every `F_{λ,σ}` is nonnegative (`L1038`). -/
theorem blockTermFunctional_nonneg {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    0 ≤ blockTermFunctional A t p lam r σ := by
  rw [blockTermFunctional_def, Phi_p_def]
  exact schattenRpowWithCore_nonneg _ _ _

/-- Signed virtual sum `F_λ = ∑_σ sgn(σ) F_{λ,σ}` (`L1040`). -/
noncomputable def blockSignedFunctional {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) * blockTermFunctional A t p lam r σ

/-- Exact equality `F_λ = Φ_p(𝕊_λ)` when `0 < p`, `lam.colLen 0 ≤ d`, and `ℓ(μ) ≤ r`. -/
theorem blockSignedFunctional_eq_Phi_p_weyl {d s r : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    blockSignedFunctional A t p lam r =
      Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape d lam) :=
  (Phi_p_weylRepOfShape_eq_sum_BPolyRep A t hp hlam hr).symm

/-- For `0 < p`, `lam.colLen 0 ≤ d`, and `ℓ(μ) ≤ r`, `F_λ ≥ 0`. -/
theorem blockSignedFunctional_nonneg {d s r : ℕ}
    (A : Fin s → Matrix (Fin d) (Fin d) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ d) (hr : (reducedDiagram d lam).colLen 0 ≤ r) :
    0 ≤ blockSignedFunctional A t p lam r := by
  rw [blockSignedFunctional_eq_Phi_p_weyl A t hp hlam hr, Phi_p_def]
  exact schattenRpowWithCore_nonneg _ _ _

/-- Virtual cancellation indicator `κ_{virt}(λ) = (∑_σ |F_{λ,σ}|) / |F_λ|` (`eq:cancellation`). -/
noncomputable def virtCancellationIndicator {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin r), |blockTermFunctional A t p lam r σ|) /
    |blockSignedFunctional A t p lam r|

/-- Whenever `F_λ ≠ 0`, `1 ≤ κ_{virt}(λ)`. -/
theorem one_le_virtCancellationIndicator {d s : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (t : Fin s → ℂ) (p : ℝ) (lam : YoungDiagram) (r : ℕ)
    (hF : blockSignedFunctional A t p lam r ≠ 0) :
    1 ≤ virtCancellationIndicator A t p lam r := by
  rw [virtCancellationIndicator, one_le_div (abs_pos.mpr hF), blockSignedFunctional]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private noncomputable def BPolyRepFinThreeSwapIso (lam : YoungDiagram)
    (hb : 0 < lam.rowLen 1 - lam.rowLen 2) :
    BPolyRep 3 lam 2 (Equiv.swap 0 1) ≅
      twoRowPolyRep 3 (detTwistExp 3 lam)
        ((reducedDiagram 3 lam).rowLen 0 + 1) ((reducedDiagram 3 lam).rowLen 1 - 1) := by
  let μ := reducedDiagram 3 lam
  let a := μ.rowLen 0
  let b := μ.rowLen 1
  have hrl := rowLen_reducedDiagram lam (by decide : 1 < 3)
  have h2 : ∀ j : Fin 2, 0 ≤ jacobiTrudiExp μ 2 (Equiv.swap 0 1) j := fun j ↦ by
    fin_cases j
    · rw [jacobiTrudiExp_def]
      change 0 ≤ (μ.rowLen 0 : ℤ) - (0 : ℕ) + (1 : ℕ)
      omega
    · rw [jacobiTrudiExp_def]
      change 0 ≤ (μ.rowLen 1 : ℤ) - (1 : ℕ) + (0 : ℕ)
      have hb_pos : 1 ≤ μ.rowLen 1 := by rw [hrl, detTwistExp_succ]; omega
      omega
  rw [BPolyRep_of_nonneg h2, jacobiTrudiTermPolyRep_of_nonneg h2, finProdPolyRep_succ,
    finProdPolyRep_succ, finProdPolyRep_zero, twoRowPolyRep_def]
  have e0 : symPowerPolyRep 3 (jacobiTrudiExp μ 2 (Equiv.swap 0 1) 0) =
      symPowerPolyRep 3 ((a + 1 : ℕ) : ℤ) := by
    simp [jacobiTrudiExp_def, a]
  have e1 : symPowerPolyRep 3 (jacobiTrudiExp μ 2 (Equiv.swap 0 1) 1) =
      symPowerPolyRep 3 ((b - 1 : ℕ) : ℤ) := by
    simp only [jacobiTrudiExp_def, Fin.val_one, Equiv.swap_apply_right, Fin.val_zero,
      Nat.cast_one, Nat.cast_zero, add_zero]
    have hb_pos : 1 ≤ b := by
      dsimp only [b, μ]
      rw [hrl, detTwistExp_succ]
      omega
    congr 2
    dsimp only [b]
    omega
  rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, e0, e1]
  exact whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))

/-- **Explicit `d = 3` cancellation indicator (`L1048–1049`)**:
for `0 < p` and `lam.colLen 0 ≤ 3`, writing `m = λ_3`, `a = λ_1 - λ_3`, `b = λ_2 - λ_3`,
`κ_{virt}(λ) = (F_+ + F_-) / |F_+ - F_-|` where `F_+, F_-` are the two nonnegative terms in
`eq:d3-functional` (and `F_- = 0`, `κ_{virt}(λ) = 1` when `b = 0`), with signed denominator
`F_λ = Φ_p(𝕊_λ)`. -/
theorem virtCancellationIndicator_fin_three {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) {p : ℝ} (hp : 0 < p)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ 3) :
    let m := detTwistExp 3 lam
    let a := lam.rowLen 0 - lam.rowLen 2
    let b := lam.rowLen 1 - lam.rowLen 2
    let Fpos := Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3 m a b))
    let Fneg := if b = 0 then 0 else
      Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3 m (a + 1) (b - 1)))
    virtCancellationIndicator A t p lam 2 = (Fpos + Fneg) / |Fpos - Fneg| ∧
      blockSignedFunctional A t p lam 2 =
        Phi_p A t p (TauCeti.isPolynomialRep_weylRepOfShape 3 lam) := by
  dsimp only
  let μ := reducedDiagram 3 lam
  have ha : μ.rowLen 0 = lam.rowLen 0 - lam.rowLen 2 := by
    rw [rowLen_reducedDiagram lam (by decide), detTwistExp_succ]
  have hb : μ.rowLen 1 = lam.rowLen 1 - lam.rowLen 2 := by
    rw [rowLen_reducedDiagram lam (by decide), detTwistExp_succ]
  have hB1 : blockTermFunctional A t p lam 2 1 =
      Phi_p A t p (polyRep_isPolynomialRep
        (twoRowPolyRep 3 (detTwistExp 3 lam)
          (lam.rowLen 0 - lam.rowLen 2) (lam.rowLen 1 - lam.rowLen 2))) := by
    rw [blockTermFunctional_def]
    have h1 : ∀ j : Fin 2, 0 ≤ jacobiTrudiExp μ 2 1 j := fun j ↦ by simp [jacobiTrudiExp_def]
    have e1 :
        BPolyRep 3 lam 2 1 ≅ twoRowPolyRep 3 (detTwistExp 3 lam) (μ.rowLen 0) (μ.rowLen 1) := by
      rw [BPolyRep_of_nonneg h1, jacobiTrudiTermPolyRep_of_nonneg h1, finProdPolyRep_succ,
        finProdPolyRep_succ, finProdPolyRep_zero, twoRowPolyRep_def]
      have f0 :
          symPowerPolyRep 3 (jacobiTrudiExp μ 2 1 0) = symPowerPolyRep 3 (μ.rowLen 0 : ℤ) := by
        simp [jacobiTrudiExp_def]
      have f1 :
          symPowerPolyRep 3 (jacobiTrudiExp μ 2 1 1) = symPowerPolyRep 3 (μ.rowLen 1 : ℤ) := by
        simp [jacobiTrudiExp_def]
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, f0, f1]
      exact whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))
    rw [Phi_p_eq_of_iso A t p e1, ha, hb]
  have hB2 : blockTermFunctional A t p lam 2 (Equiv.swap 0 1) =
      if lam.rowLen 1 - lam.rowLen 2 = 0 then 0 else
        Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3 (detTwistExp 3 lam)
          (lam.rowLen 0 - lam.rowLen 2 + 1) (lam.rowLen 1 - lam.rowLen 2 - 1))) := by
    rw [blockTermFunctional_def]
    by_cases hb0 : lam.rowLen 1 - lam.rowLen 2 = 0
    · rw [ite_eq_left hb0]
      exact Phi_p_BPolyRep_of_neg A t hp ⟨1, by simp [jacobiTrudiExp_def, μ, hb, hb0]⟩
    · rw [ite_eq_right hb0]
      have hbpos : 0 < lam.rowLen 1 - lam.rowLen 2 := Nat.pos_of_ne_zero hb0
      have e2 := BPolyRepFinThreeSwapIso lam hbpos
      rw [Phi_p_eq_of_iso A t p e2, ha, hb]
  have hsum2 (g : Equiv.Perm (Fin 2) → ℝ) :
      ∑ σ : Equiv.Perm (Fin 2), g σ = g 1 + g (Equiv.swap 0 1) := by
    rw [Equiv.Perm.univ_fin_two, Finset.sum_pair fun h ↦ by
      simpa using congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h]
  refine ⟨?_, blockSignedFunctional_eq_Phi_p_weyl A t hp hlam (reducedDiagram_colLen_le 3 lam)⟩
  rw [virtCancellationIndicator, blockSignedFunctional, hsum2, hsum2]
  simp only [map_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg,
    neg_one_mul, ← sub_eq_add_neg, hB1, hB2]
  rw [abs_of_nonneg (by rw [Phi_p_def]; exact schattenRpowWithCore_nonneg _ _ _),
    abs_of_nonneg (by
      split_ifs
      · exact le_rfl
      · rw [Phi_p_def]; exact schattenRpowWithCore_nonneg _ _ _)]

/-- Global aggregated cancellation indicator for `d = 3` from `eq:d3-aggregated` (`L1050–1051`):
`∑_{(m,u,v)} |c_{m,u,v}| ‖∑_i t_i det(A_i)^m (Sym^u(A_i) ⊗ Sym^v(A_i))‖_p^p / ‖X_n‖_p^p`. -/
noncomputable def d3AggregatedCancellationIndicator {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) (n : ℕ) (p : ℝ) : ℝ :=
  (∑ k ∈ d3AggregatedKeys n,
    |(d3AggregatedWeight n k.1 k.2.1 k.2.2 : ℝ)| *
      Matrix.schattenNorm p
        (∑ i : Fin s, (t i * (A i).det ^ k.1) •
          ((symPowerMatrix 3 k.2.1 (A i)) ⊗ₖ (symPowerMatrix 3 k.2.2 (A i)))) ^ p) /
    (Matrix.schattenNorm p (linCombTensorPower A t n) ^ p)

/-- Whenever `X_n ≠ 0` and `0 < p`, the global aggregated cancellation indicator satisfies
`1 ≤ κ`. -/
theorem one_le_d3AggregatedCancellationIndicator {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p)
    (hX : linCombTensorPower A t n ≠ 0) :
    1 ≤ d3AggregatedCancellationIndicator A t n p := by
  have hnorm_pos : 0 < Matrix.schattenNorm p (linCombTensorPower A t n) ^ p :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne (Matrix.schattenNorm_nonneg p _)
      (Ne.symm (mt (Matrix.schattenNorm_eq_zero_iff hp).mp hX))) p
  rw [d3AggregatedCancellationIndicator, one_le_div hnorm_pos]
  conv_lhs => rw [← abs_of_pos hnorm_pos,
    schattenRpow_linCombTensorPower_fin_three_aggregated A t n hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _)]

/-- Key aggregation never increases the cancellation numerator (and leaves the denominator
`‖X_n‖_p^p` invariant), so aggregation preserves or improves numerical cancellation relative to
the unaggregated `d = 3` sum. -/
theorem d3AggregatedCancellation_numerator_le_unaggregated {s : ℕ}
    (A : Fin s → Matrix (Fin 3) (Fin 3) ℂ) (t : Fin s → ℂ) (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (∑ k ∈ d3AggregatedKeys n,
      |(d3AggregatedWeight n k.1 k.2.1 k.2.2 : ℝ)| *
        Matrix.schattenNorm p
          (∑ i : Fin s, (t i * (A i).det ^ k.1) •
            ((symPowerMatrix 3 k.2.1 (A i)) ⊗ₖ (symPowerMatrix 3 k.2.2 (A i)))) ^ p) ≤
      ∑ lam : ActivePartitions 3 n, (spechtDim lam.1 : ℝ) *
        (Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3
          (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
          ((YoungDiagram.ofPartition lam.1).rowLen 0 - (YoungDiagram.ofPartition lam.1).rowLen 2)
          ((YoungDiagram.ofPartition lam.1).rowLen 1 - (YoungDiagram.ofPartition lam.1).rowLen 2)))
          + (if (YoungDiagram.ofPartition lam.1).rowLen 1 -
              (YoungDiagram.ofPartition lam.1).rowLen 2 = 0 then 0 else
            Phi_p A t p (polyRep_isPolynomialRep (twoRowPolyRep 3
              (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
              ((YoungDiagram.ofPartition lam.1).rowLen 0 -
                (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
              ((YoungDiagram.ofPartition lam.1).rowLen 1 -
                (YoungDiagram.ofPartition lam.1).rowLen 2 - 1))))) := by
  let g : ℕ → ℕ → ℕ → ℝ := fun m u v ↦
    Matrix.schattenNorm p
      (∑ i : Fin s, (t i * (A i).det ^ m) •
        ((symPowerMatrix 3 u (A i)) ⊗ₖ (symPowerMatrix 3 v (A i)))) ^ p
  have hg_nn (m u v : ℕ) : 0 ≤ g m u v :=
    Real.rpow_nonneg (Matrix.schattenNorm_nonneg _ _) _
  have hsub :
      (∑ k ∈ d3AggregatedKeys n, |(d3AggregatedWeight n k.1 k.2.1 k.2.2 : ℝ)| * g k.1 k.2.1 k.2.2) ≤
        ∑ k ∈ d3AggregatedKeys n,
          (∑ lam : ActivePartitions 3 n,
            let μ := YoungDiagram.ofPartition lam.1
            let m' := μ.rowLen 2
            let a := μ.rowLen 0 - m'
            let b := μ.rowLen 1 - m'
            ((if k = (m', a, b) then (spechtDim lam.1 : ℝ) else 0) +
              if 0 < b ∧ k = (m', a + 1, b - 1) then (spechtDim lam.1 : ℝ) else 0)) *
            g k.1 k.2.1 k.2.2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hg_nn _ _ _)
    have hw : (d3AggregatedWeight n k.1 k.2.1 k.2.2 : ℝ) =
        ∑ lam : ActivePartitions 3 n,
          let μ := YoungDiagram.ofPartition lam.1
          let m' := μ.rowLen 2
          let a := μ.rowLen 0 - m'
          let b := μ.rowLen 1 - m'
          ((if k = (m', a, b) then (spechtDim lam.1 : ℝ) else 0) -
            if 0 < b ∧ k = (m', a + 1, b - 1) then (spechtDim lam.1 : ℝ) else 0) := by
      rw [d3AggregatedWeight_def, Int.cast_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      dsimp only
      rw [Int.cast_sub]
      congr 1 <;> split_ifs <;> simp
    rw [hw]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun lam _ ↦ ?_)
    dsimp only
    exact (abs_sub _ _).trans (add_le_add
      (by split_ifs <;> simp) (by split_ifs <;> simp))
  have hswap :
      (∑ k ∈ d3AggregatedKeys n,
          (∑ lam : ActivePartitions 3 n,
            let μ := YoungDiagram.ofPartition lam.1
            let m' := μ.rowLen 2
            let a := μ.rowLen 0 - m'
            let b := μ.rowLen 1 - m'
            ((if k = (m', a, b) then (spechtDim lam.1 : ℝ) else 0) +
              if 0 < b ∧ k = (m', a + 1, b - 1) then (spechtDim lam.1 : ℝ) else 0)) *
            g k.1 k.2.1 k.2.2) ≤
        ∑ lam : ActivePartitions 3 n, (spechtDim lam.1 : ℝ) *
          (g (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
              ((YoungDiagram.ofPartition lam.1).rowLen 0 -
                (YoungDiagram.ofPartition lam.1).rowLen 2)
              ((YoungDiagram.ofPartition lam.1).rowLen 1 -
                (YoungDiagram.ofPartition lam.1).rowLen 2) +
            if (YoungDiagram.ofPartition lam.1).rowLen 1 -
                (YoungDiagram.ofPartition lam.1).rowLen 2 = 0 then 0 else
              g (detTwistExp 3 (YoungDiagram.ofPartition lam.1))
                ((YoungDiagram.ofPartition lam.1).rowLen 0 -
                  (YoungDiagram.ofPartition lam.1).rowLen 2 + 1)
                ((YoungDiagram.ofPartition lam.1).rowLen 1 -
                  (YoungDiagram.ofPartition lam.1).rowLen 2 - 1)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun lam _ ↦ ?_
    rw [detTwistExp_succ]
    set μ := YoungDiagram.ofPartition lam.1
    set m := μ.rowLen 2
    set a := μ.rowLen 0 - m
    set b := μ.rowLen 1 - m
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 :
        (∑ k ∈ d3AggregatedKeys n,
            (if k = (m, a, b) then (spechtDim lam.1 : ℝ) else 0) * g k.1 k.2.1 k.2.2) ≤
          (spechtDim lam.1 : ℝ) * g m a b := by
      rw [show (∑ k ∈ d3AggregatedKeys n,
          (if k = (m, a, b) then (spechtDim lam.1 : ℝ) else 0) * g k.1 k.2.1 k.2.2) =
          ∑ k ∈ d3AggregatedKeys n,
            if k = (m, a, b) then (spechtDim lam.1 : ℝ) * g m a b else 0 from
        Finset.sum_congr rfl fun k _ ↦ by split_ifs with hk <;> simp [hk]]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _ _ _)
    have h2 :
        (∑ k ∈ d3AggregatedKeys n,
            (if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℝ) else 0) *
              g k.1 k.2.1 k.2.2) ≤
          (spechtDim lam.1 : ℝ) * (if b = 0 then 0 else g m (a + 1) (b - 1)) := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        rw [ite_eq_right hb0, show (∑ k ∈ d3AggregatedKeys n,
            (if 0 < b ∧ k = (m, a + 1, b - 1) then (spechtDim lam.1 : ℝ) else 0) *
              g k.1 k.2.1 k.2.2) =
            ∑ k ∈ d3AggregatedKeys n,
              if k = (m, a + 1, b - 1) then
                (spechtDim lam.1 : ℝ) * g m (a + 1) (b - 1)
              else 0 from
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [hbpos, true_and]
            split_ifs with hk <;> simp [hk]]
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg _) (hg_nn _ _ _)
    calc
      _ ≤ (spechtDim lam.1 : ℝ) * g m a b +
          (spechtDim lam.1 : ℝ) * (if b = 0 then 0 else g m (a + 1) (b - 1)) := add_le_add h1 h2
      _ = (spechtDim lam.1 : ℝ) * (g m a b + if b = 0 then 0 else g m (a + 1) (b - 1)) := by
          rw [mul_add]
  refine hsub.trans (hswap.trans_eq (Finset.sum_congr rfl fun lam _ ↦ ?_))
  dsimp only [g]
  congr 2
  · exact (Phi_p_twoRowPolyRep_eq_matrix A t hp _ _ _).symm
  · split_ifs <;> [rfl; exact (Phi_p_twoRowPolyRep_eq_matrix A t hp _ _ _).symm]

end CancellationDiagnostics

end Papers.arxiv_2609_04341
