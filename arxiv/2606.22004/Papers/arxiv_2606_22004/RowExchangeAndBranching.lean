module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2606_22004.Freezing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Row Exchange and Branching Rules

This module proves the two-row exchange lemma (`thm:row-exchange`, `eq:row-exchange`) and the
finite-width Cauchy-type branching rules (`thm:branching-rule`, `eq:branching-rule`,
`eq:branching-rule-T`), building on `Freezing.lean`; the infinite-column limits under `(2.6)` are
proved in `BranchingLimit.lean`.

## Main declarations

* `Papers.arxiv_2606_22004.twoRow_rowExchange_finite`, `rowExchange_tendsto`: finite-width and
  asymptotic row-exchange identities (Lemma 2.1).
* `Papers.arxiv_2606_22004.branching_rule_F_finite`: finite-width Cauchy branching rule for `F`
  and `G` (Proposition 2.2).
* `Papers.arxiv_2606_22004.branching_rule_FT_finite`: finite-width dual left-tail branching
  rule for `G` and `FT` (Proposition 2.2).

## Source correspondence

* `sections/two.tex` (lines 42-105): Lemma 2.1
  (`thm:row-exchange`) and Proposition 2.2 (`thm:branching-rule`).
* `longtikzs.sty` (lines 744-1150): boundary-condition and
  zipper diagrams.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section RowExchange

variable {K : Type*} [Field K]

private lemma field_swap_solve {c s x y z w : K} (hc : c ≠ 0) (hs : s ≠ 0)
    (h : x = (s / c) * y + w * z) : y = (c / s) * x - (c / s) * w * z := by
  field_simp [hc, hs] at h ⊢
  calc s * y = x * c - c * w * z := by rw [h]; ring
    _ = c * (x - w * z) := by ring

private lemma twoRow_ybe_swap_right {r α vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hv : vRt ≠ 0) (hz : zRt ≠ 0) (hvz : 1 - (vRt / zRt) ^ 2 ≠ 0)
    (N : ℕ) (uRt : Fin N → K) (hu : ∀ j, uRt j ≠ 0)
    (huv : ∀ j, (uRt j / vRt) ^ 2 - r ^ 2 ≠ 0) (bot top : Fin N → Bool) :
    (∑ mid : Fin N → Bool,
      rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false true mid top *
        rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false bot mid) =
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) *
      (∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false mid top *
          rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false true bot mid) -
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) * (vRt / zRt) *
      (∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false false mid top *
          rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false true bot mid) := by
  have hzip := twoRow_ybe_zipper N (rMatrix r α (vRt / zRt))
    (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) (fun j ↦ lMatrix r α (uRt j / vRt))
    (fun j ↦ ybe_RLpL hr1 hr0 hα (hu j) hz hv (huv j)) false false true false bot top
  simp only [Fintype.sum_bool, rMatrix_def, sixVertexMatrix_apply,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] at hzip
  have hcF : couplingF r ((vRt / zRt) ^ 2) ≠ 0 := by rw [couplingF_apply]; exact div_ne_zero hr1 hvz
  exact field_swap_solve hcF (pow_ne_zero 2 hα) hzip

private lemma twoRow_ybe_swap_left {r α vRt zRt : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hv : vRt ≠ 0) (hz : zRt ≠ 0) (hvz : 1 - (vRt / zRt) ^ 2 ≠ 0)
    (N : ℕ) (uRt : Fin N → K) (hu : ∀ j, uRt j ≠ 0)
    (huv : ∀ j, (uRt j / vRt) ^ 2 - r ^ 2 ≠ 0) (bot top : Fin N → Bool) :
    (∑ mid : Fin N → Bool,
      rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false mid top *
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) true false bot mid) =
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) *
      (∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) true false mid top *
          rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false bot mid) -
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) * (vRt / zRt) *
      (∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) true false mid top *
          rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false false bot mid) := by
  have hzip := twoRow_ybe_zipper N (rMatrix r α (vRt / zRt))
    (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) (fun j ↦ lMatrix r α (uRt j / vRt))
    (fun j ↦ ybe_RLpL hr1 hr0 hα (hu j) hz hv (huv j)) true false false false bot top
  simp only [Fintype.sum_bool, rMatrix_def, sixVertexMatrix_apply,
    mul_zero, zero_mul, add_zero, zero_add, one_mul] at hzip
  have hcF : couplingF r ((vRt / zRt) ^ 2) ≠ 0 := by rw [couplingF_apply]; exact div_ne_zero hr1 hvz
  have hzip' :
      (∑ mid : Fin N → Bool,
          rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) true false mid top *
            rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false bot mid) =
        (α ^ 2 / couplingF r ((vRt / zRt) ^ 2)) *
          (∑ mid : Fin N → Bool,
            rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) false false mid top *
              rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) true false bot mid) +
        (vRt / zRt) *
          (∑ mid : Fin N → Bool,
            rowTransfer N (fun j ↦ lMatrix r α (uRt j / vRt)) true false mid top *
              rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt j / zRt)) false false bot mid) := by
    calc _ = _ := hzip.symm
      _ = _ := by ring
  exact field_swap_solve hcF (pow_ne_zero 2 hα) hzip'

private lemma twoRow_right_tail_prod (N₀ N₂ : ℕ)
    (T B : Fin (N₀ + N₂) → Matrix (Bool × Bool) (Bool × Bool) K)
    (hT : ∀ j, IsParticleConserving (T j)) (hB : ∀ j, IsParticleConserving (B j))
    (bot top : Fin (N₀ + N₂) → Bool)
    (hbot : ∀ j : Fin N₂, bot (Fin.natAdd N₀ j) = false)
    (htop : ∀ j : Fin N₂, top (Fin.natAdd N₀ j) = false) :
    (∑ mid : Fin (N₀ + N₂) → Bool,
      rowTransfer (N₀ + N₂) T false false mid top *
        rowTransfer (N₀ + N₂) B false true bot mid) =
    (∑ mid : Fin N₀ → Bool,
      rowTransfer N₀ (fun j ↦ T (Fin.castAdd N₂ j)) false false mid
          (fun j ↦ top (Fin.castAdd N₂ j)) *
        rowTransfer N₀ (fun j ↦ B (Fin.castAdd N₂ j)) false true
          (fun j ↦ bot (Fin.castAdd N₂ j)) mid) *
      ∏ j : Fin N₂,
        (vertexEntry (T (Fin.natAdd N₀ j)) false false false false *
          vertexEntry (B (Fin.natAdd N₀ j)) true false true false) := by
  rw [sum_fin_add_bool N₀ N₂]
  have htt : (fun j : Fin N₂ ↦ top (Fin.natAdd N₀ j)) = (fun _ ↦ false) := funext htop
  have hbt : (fun j : Fin N₂ ↦ bot (Fin.natAdd N₀ j)) = (fun _ ↦ false) := funext hbot
  have htermT : ∀ m₁ m₂, rowTransfer (N₀ + N₂) T false false (Fin.append m₁ m₂) top =
      if m₂ = (fun _ ↦ false) then
        rowTransfer N₀ (fun j ↦ T (Fin.castAdd N₂ j)) false false m₁
            (fun j ↦ top (Fin.castAdd N₂ j)) *
          ∏ j : Fin N₂, vertexEntry (T (Fin.natAdd N₀ j)) false false false false
      else 0 := by
    intro m₁ m₂; rw [rowTransfer_add]; simp only [Fin.append_left, Fin.append_right, htt]
    have hz := fun x ↦ rowTransfer_zero_right false N₂
      (fun j ↦ T (Fin.natAdd N₀ j)) (fun j ↦ hT (Fin.natAdd N₀ j)) x m₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    simp_rw [hz, Fintype.sum_bool]; by_cases hm : m₂ = (fun _ ↦ false) <;> simp [hm]
  have htermB : ∀ m₁, rowTransfer (N₀ + N₂) B false true bot (Fin.append m₁ (fun _ ↦ false)) =
      rowTransfer N₀ (fun j ↦ B (Fin.castAdd N₂ j)) false true
          (fun j ↦ bot (Fin.castAdd N₂ j)) m₁ *
        ∏ j : Fin N₂, vertexEntry (B (Fin.natAdd N₀ j)) true false true false := by
    intro m₁; rw [rowTransfer_add]; simp only [Fin.append_left, Fin.append_right, hbt]
    have hz := fun x ↦ rowTransfer_zero_right true N₂
      (fun j ↦ B (Fin.natAdd N₀ j)) (fun j ↦ hB (Fin.natAdd N₀ j)) x (fun _ ↦ false)
    simp only [↓reduceIte] at hz
    simp_rw [hz, Fintype.sum_bool]; simp
  have hcollapse : ∀ m₁ : Fin N₀ → Bool,
      (∑ m₂ : Fin N₂ → Bool,
        rowTransfer (N₀ + N₂) T false false (Fin.append m₁ m₂) top *
          rowTransfer (N₀ + N₂) B false true bot (Fin.append m₁ m₂)) =
      (rowTransfer N₀ (fun j ↦ T (Fin.castAdd N₂ j)) false false m₁
          (fun j ↦ top (Fin.castAdd N₂ j)) *
        rowTransfer N₀ (fun j ↦ B (Fin.castAdd N₂ j)) false true
          (fun j ↦ bot (Fin.castAdd N₂ j)) m₁) *
        ∏ j : Fin N₂,
          (vertexEntry (T (Fin.natAdd N₀ j)) false false false false *
            vertexEntry (B (Fin.natAdd N₀ j)) true false true false) := by
    intro m₁; rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [htermT m₁ (fun _ ↦ false), ↓reduceIte, htermB m₁, Finset.prod_mul_distrib]; ring
    · intro m₂ _ hne; rw [htermT m₁ m₂, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hcollapse, ← Finset.sum_mul]

/-- **Lemma 2.1 (finite-width row exchange, `thm:row-exchange`)**: commuting a dotted `L'`-row
(top, right boundary `1`) with an undotted `L`-row (bottom, right boundary `0`) on `N ≥ N₀`
columns when `bot` and `top` vanish on `[N₀, N)`. -/
theorem twoRow_rowExchange_finite
    {r α vRt zRt : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hv : vRt ≠ 0) (hz : zRt ≠ 0) (hvz : 1 - (vRt / zRt) ^ 2 ≠ 0)
    (N₀ N : ℕ) (hN : N₀ ≤ N)
    (uRt : ℕ → K) (hu : ∀ j, j < N → uRt (j + 1) ≠ 0)
    (huv : ∀ j, j < N → (uRt (j + 1) / vRt) ^ 2 - r ^ 2 ≠ 0)
    (bot top : ℕ → Bool)
    (hbot : ∀ j, N₀ ≤ j → j < N → bot j = false)
    (htop : ∀ j, N₀ ≤ j → j < N → top j = false) :
    (∑ mid : Fin N → Bool,
      rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
          false true mid (fun j ↦ top j.1) *
        rowTransfer N (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
          false false (fun j ↦ bot j.1) mid) =
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) *
      (∑ mid : Fin N₀ → Bool,
        rowTransfer N₀ (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
            false false mid (fun j ↦ top j.1) *
          rowTransfer N₀ (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
            false true (fun j ↦ bot j.1) mid) -
    (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) * (vRt / zRt) *
      (∑ mid : Fin N₀ → Bool,
        rowTransfer N₀ (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
            false false mid (fun j ↦ top j.1) *
          rowTransfer N₀ (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
            false true (fun j ↦ bot j.1) mid) *
      ∏ j ∈ Finset.Ico N₀ N,
        ((weightW1 r α ((uRt (j + 1) / zRt) ^ 2) / weightW4 α ((uRt (j + 1) / zRt) ^ 2)) *
          (weightW4 α ((uRt (j + 1) / vRt) ^ 2) / weightW1 r α ((uRt (j + 1) / vRt) ^ 2))) := by
  rw [twoRow_ybe_swap_right hr1 hr0 hα hv hz hvz N (fun j ↦ uRt (j.1 + 1))
    (fun j ↦ hu j.1 j.2) (fun j ↦ huv j.1 j.2) (fun j ↦ bot j.1) (fun j ↦ top j.1)]
  have hadd : N₀ + (N - N₀) = N := Nat.add_sub_of_le hN
  have hfreeze (T B : ℕ → Matrix (Bool × Bool) (Bool × Bool) K)
      (hT : ∀ j, IsParticleConserving (T j)) (hB : ∀ j, IsParticleConserving (B j)) :
      (∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ T j.1) false false mid (fun j ↦ top j.1) *
          rowTransfer N (fun j ↦ B j.1) false true (fun j ↦ bot j.1) mid) =
      (∑ mid : Fin N₀ → Bool,
        rowTransfer N₀ (fun j ↦ T j.1) false false mid (fun j ↦ top j.1) *
          rowTransfer N₀ (fun j ↦ B j.1) false true (fun j ↦ bot j.1) mid) *
        ∏ j ∈ Finset.Ico N₀ N,
          (vertexEntry (T j) false false false false *
            vertexEntry (B j) true false true false) := by
    let e : (Fin N → Bool) ≃ (Fin (N₀ + (N - N₀)) → Bool) :=
      Equiv.piCongrLeft' (fun _ ↦ Bool) (Fin.castOrderIso hadd.symm).toEquiv
    have hsum :
        (∑ mid : Fin N → Bool,
          rowTransfer N (fun j ↦ T j.1) false false mid (fun j ↦ top j.1) *
            rowTransfer N (fun j ↦ B j.1) false true (fun j ↦ bot j.1) mid) =
        ∑ mid : Fin (N₀ + (N - N₀)) → Bool,
          rowTransfer (N₀ + (N - N₀)) (fun j ↦ T j.1) false false mid (fun j ↦ top j.1) *
            rowTransfer (N₀ + (N - N₀)) (fun j ↦ B j.1) false true (fun j ↦ bot j.1) mid := by
      refine Fintype.sum_equiv e _ _ fun mid ↦ ?_
      have hm : ∀ j : Fin N, mid j = e mid (Fin.cast hadd.symm j) := fun j ↦ by simp [e]
      congr 1
      · exact rowTransfer_cast hadd.symm _ _ false false mid (fun j ↦ top j.1)
          (e mid) (fun j ↦ top j.1) (fun _ ↦ by simp) hm (fun _ ↦ by simp)
      · exact rowTransfer_cast hadd.symm _ _ false true (fun j ↦ bot j.1) mid
          (fun j ↦ bot j.1) (e mid) (fun _ ↦ by simp) (fun _ ↦ by simp) hm
    rw [hsum, twoRow_right_tail_prod N₀ (N - N₀) (fun j ↦ T j.1) (fun j ↦ B j.1)
      (fun j ↦ hT j.1) (fun j ↦ hB j.1) (fun j ↦ bot j.1) (fun j ↦ top j.1)
      (fun j ↦ hbot (N₀ + j.1) (Nat.le_add_right _ _) (by omega))
      (fun j ↦ htop (N₀ + j.1) (Nat.le_add_right _ _) (by omega))]
    congr 1; simp only [Fin.val_natAdd]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦
      vertexEntry (T (N₀ + k)) false false false false *
        vertexEntry (B (N₀ + k)) true false true false) (N - N₀)]
    have hico : Finset.Ico N₀ N = Finset.image (N₀ + ·) (Finset.range (N - N₀)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - N₀, by omega, by omega⟩, fun ⟨k, hk, hkx⟩ ↦ hkx ▸ by omega⟩
    rw [hico, Finset.prod_image (fun a _ b _ h ↦ Nat.add_left_cancel h)]
  have hf1 := hfreeze (fun j ↦ lMatrix r α (uRt (j + 1) / vRt))
    (fun j ↦ lPrimeMatrix r α (uRt (j + 1) / zRt))
    (fun _ ↦ isParticleConserving_lMatrix r α _) (fun _ ↦ isParticleConserving_lPrimeMatrix r α _)
  have hf2 := hfreeze (fun j ↦ lPrimeMatrix r α (uRt (j + 1) / zRt))
    (fun j ↦ lMatrix r α (uRt (j + 1) / vRt))
    (fun _ ↦ isParticleConserving_lPrimeMatrix r α _) (fun _ ↦ isParticleConserving_lMatrix r α _)
  simp only [vertexEntry_lMatrix_empty, vertexEntry_lPrimeMatrix_occupied,
    mul_one, Finset.prod_const_one] at hf1
  simp only [vertexEntry_lPrimeMatrix_empty, vertexEntry_lMatrix_occupied] at hf2
  rw [hf1, hf2]; ring

/-- **Lemma 2.1 (infinite-column limit, `thm:row-exchange`, `eq:row-exchange`)**: under the
exponential contraction assumption (`eq:assumption1`), the finite-width two-row partition function
converges as `N → ∞` to `(f(v/z) / α^2)` times the swapped `N₀`-column partition function. -/
theorem rowExchange_tendsto
    {r α vRt zRt : ℂ} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    (hv : vRt ≠ 0) (hz : zRt ≠ 0) (hvz : 1 - (vRt / zRt) ^ 2 ≠ 0)
    (N₀ : ℕ) (uRt : ℕ → ℂ) (hu : ∀ j, uRt (j + 1) ≠ 0)
    (huv : ∀ j, (uRt (j + 1) / vRt) ^ 2 - r ^ 2 ≠ 0)
    (bot top : ℕ → Bool) (hbot : ∀ j, N₀ ≤ j → bot j = false)
    (htop : ∀ j, N₀ ≤ j → top j = false) (δ : ℝ) (hδ1 : δ < 1)
    (hAssump : ∀ j, N₀ ≤ j →
      ‖(weightW1 r α ((uRt (j + 1) / zRt) ^ 2) / weightW4 α ((uRt (j + 1) / zRt) ^ 2)) *
        (weightW4 α ((uRt (j + 1) / vRt) ^ 2) / weightW1 r α ((uRt (j + 1) / vRt) ^ 2))‖ ≤ δ) :
    Filter.Tendsto
      (fun N ↦ ∑ mid : Fin N → Bool,
        rowTransfer N (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
            false true mid (fun j ↦ top j.1) *
          rowTransfer N (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
            false false (fun j ↦ bot j.1) mid)
      Filter.atTop
      (nhds ((couplingF r ((vRt / zRt) ^ 2) / α ^ 2) *
        ∑ mid : Fin N₀ → Bool,
          rowTransfer N₀ (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
              false false mid (fun j ↦ top j.1) *
            rowTransfer N₀ (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
              false true (fun j ↦ bot j.1) mid)) := by
  let L : ℂ := (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) *
    ∑ mid : Fin N₀ → Bool,
      rowTransfer N₀ (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
          false false mid (fun j ↦ top j.1) *
        rowTransfer N₀ (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
          false true (fun j ↦ bot j.1) mid
  let C₀ : ℂ := (couplingF r ((vRt / zRt) ^ 2) / α ^ 2) * (vRt / zRt) *
    ∑ mid : Fin N₀ → Bool,
      rowTransfer N₀ (fun j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt))
          false false mid (fun j ↦ top j.1) *
        rowTransfer N₀ (fun j ↦ lMatrix r α (uRt (j.1 + 1) / vRt))
          false true (fun j ↦ bot j.1) mid
  let ratio : ℕ → ℂ := fun j ↦
    (weightW1 r α ((uRt (j + 1) / zRt) ^ 2) / weightW4 α ((uRt (j + 1) / zRt) ^ 2)) *
      (weightW4 α ((uRt (j + 1) / vRt) ^ 2) / weightW1 r α ((uRt (j + 1) / vRt) ^ 2))
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hAssump N₀ le_rfl)
  have hpow : Filter.Tendsto (fun N : ℕ ↦ ‖C₀‖ * δ ^ (N - N₀)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).comp
      (Filter.tendsto_sub_atTop_nat N₀)).const_mul ‖C₀‖
  have hrem : Filter.Tendsto (fun N : ℕ ↦ C₀ * ∏ j ∈ Finset.Ico N₀ N, ratio j)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩) hpow
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans ?_) (norm_nonneg _)
    have hprod_le : ∀ s : Finset ℕ, (∀ j ∈ s, ‖ratio j‖ ≤ δ) →
        ∏ j ∈ s, ‖ratio j‖ ≤ δ ^ s.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hs a (Finset.mem_insert_self a s))
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hδ0
    simpa [Nat.card_Ico] using hprod_le (Finset.Ico N₀ N)
      fun j hj ↦ hAssump j (Finset.mem_Ico.mp hj).1
  refine (by simpa [sub_zero] using tendsto_const_nhds.sub hrem :
    Filter.Tendsto (fun N : ℕ ↦ L - C₀ * ∏ j ∈ Finset.Ico N₀ N, ratio j)
      Filter.atTop (nhds L)).congr' (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  exact (twoRow_rowExchange_finite hr1 hr0 hα hv hz hvz N₀ N hN uRt
    (fun j _ ↦ hu j) (fun j _ ↦ huv j) bot top
    (fun j hj _ ↦ hbot j hj) (fun j hj _ ↦ htop j hj)).symm

end RowExchange

section BranchingFinite

variable {K : Type*} [Field K]

private def countTrue {N : ℕ} (f : Fin N → Bool) : ℕ := ∑ j : Fin N, boolNat (f j)

private lemma countTrue_eq_card {N : ℕ} (f : Fin N → Bool) :
    countTrue f = (Finset.univ.filter fun j ↦ f j = true).card := by
  simp only [countTrue, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ by cases f j <;> simp

private lemma lPrimeMatrix_boolNat_conserving {r α ζRt : K} {l b rt t : Bool}
    (h : vertexEntry (lPrimeMatrix r α ζRt) l b rt t ≠ 0) :
    boolNat l + boolNat b = boolNat rt + boolNat t := by
  have h1 := lPrimeMatrix_particle_conservation h
  cases l <;> cases b <;> cases rt <;> cases t <;> simp_all

private lemma rowTransfer_particle_count (N : ℕ)
    (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j l b r t, vertexEntry (M j) l b r t ≠ 0 →
      boolNat l + boolNat b = boolNat r + boolNat t)
    (lBC rBC : Bool) (bot top : Fin N → Bool)
    (hne : rowTransfer N M lBC rBC bot top ≠ 0) :
    boolNat lBC + countTrue bot = boolNat rBC + countTrue top := by
  rw [rowTransfer_def] at hne
  obtain ⟨h, _, hif⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hif with hc
  · have hsum : (∑ j : Fin N, boolNat (h j.castSucc)) + countTrue bot =
        (∑ j : Fin N, boolNat (h j.succ)) + countTrue top := by
      simp only [countTrue, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact hM j _ _ _ _ (Finset.prod_ne_zero_iff.mp hif j (Finset.mem_univ j))
    have htel : boolNat (h 0) + ∑ j : Fin N, boolNat (h j.succ) =
        (∑ j : Fin N, boolNat (h j.castSucc)) + boolNat (h ⟨N, Nat.lt_succ_self N⟩) := by
      rw [← Fin.sum_univ_succ (fun i : Fin (N + 1) ↦ boolNat (h i)),
        Fin.sum_univ_castSucc (fun i : Fin (N + 1) ↦ boolNat (h i))]; rfl
    rw [hc.1, hc.2] at htel; omega
  · exact absurd rfl hif

private lemma rectPartition_particle_count (M N : ℕ)
    (verts : Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hverts : ∀ i j l b r t, vertexEntry (verts i j) l b r t ≠ 0 →
      boolNat l + boolNat b = boolNat r + boolNat t)
    (leftBC rightBC : Fin M → Bool) (botBC topBC : Fin N → Bool)
    (hne : rectPartition M N verts leftBC rightBC botBC topBC ≠ 0) :
    (∑ i : Fin M, boolNat (leftBC i)) + countTrue botBC =
      (∑ i : Fin M, boolNat (rightBC i)) + countTrue topBC := by
  induction M generalizing topBC with
  | zero =>
      simp only [rectPartition_zero] at hne
      split_ifs at hne with hb
      · simp [hb]
      · exact absurd rfl hne
  | succ m ih =>
      rw [rectPartition_succ] at hne
      obtain ⟨mid, _, hmid⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := rowTransfer_particle_count N (verts 0) (hverts 0) (leftBC 0) (rightBC 0)
        mid topBC (mul_ne_zero_iff.mp hmid).1
      have h2 := ih (fun i ↦ verts i.succ) (fun i ↦ hverts i.succ)
        (fun i ↦ leftBC i.succ) (fun i ↦ rightBC i.succ) mid (mul_ne_zero_iff.mp hmid).2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; omega

private lemma posIndicator_countTrue (k N : ℕ) (x : Fin k → ℕ) (hx : IsBoundedPos N x) :
    countTrue (posIndicator N x) = k := by
  rw [countTrue_eq_card]
  let f : Fin k → Fin N := fun i ↦ ⟨x i - 1, by
    have := ((isBoundedPos_iff N x).mp hx).1.1 i
    have := ((isBoundedPos_iff N x).mp hx).2 i; omega⟩
  have hf : StrictMono f := fun i j h ↦ Fin.lt_def.mpr (by
    have hi1 := ((isBoundedPos_iff N x).mp hx).1.1 i
    have hj1 := ((isBoundedPos_iff N x).mp hx).1.1 j
    have hij := ((isBoundedPos_iff N x).mp hx).1.2 h
    change x i - 1 < x j - 1; omega)
  have hfilt : (Finset.univ.filter fun j : Fin N ↦ posIndicator N x j = true) =
      Finset.univ.image f := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, posIndicator_apply,
      decide_eq_true_eq, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Fin.ext (by simp [f]; omega)⟩, fun ⟨i, hi⟩ ↦ ⟨i, by
      have := ((isBoundedPos_iff N x).mp hx).1.1 i; rw [← hi]; simp [f]; omega⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ hf.injective, Finset.card_fin]

private def posIndicatorEquiv (k N : ℕ) :
    {x : Fin k → ℕ // IsBoundedPos N x} ≃ {mid : Fin N → Bool // countTrue mid = k} where
  toFun x := ⟨posIndicator N x.1, posIndicator_countTrue k N x.1 x.2⟩
  invFun mid :=
    let S := Finset.univ.filter fun j : Fin N ↦ mid.1 j = true
    let hS : S.card = k := (countTrue_eq_card mid.1).symm.trans mid.2
    ⟨fun i ↦ (S.orderEmbOfFin hS i).1 + 1,
     (isBoundedPos_iff N _).mpr ⟨⟨fun _ ↦ Nat.succ_pos _, fun _ _ h ↦
        Nat.add_lt_add_right ((S.orderEmbOfFin hS).strictMono h) 1⟩,
      fun i ↦ (S.orderEmbOfFin hS i).isLt⟩⟩
  left_inv x := by
    ext i
    let S := Finset.univ.filter fun j : Fin N ↦ posIndicator N x.1 j = true
    have hS : S.card = k :=
      (countTrue_eq_card (posIndicator N x.1)).symm.trans (posIndicator_countTrue k N x.1 x.2)
    let f : Fin k → Fin N := fun i ↦ ⟨x.1 i - 1, by
      have := ((isBoundedPos_iff N x.1).mp x.2).1.1 i
      have := ((isBoundedPos_iff N x.1).mp x.2).2 i; omega⟩
    have hf_mem : ∀ j, f j ∈ S := fun j ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, posIndicator_apply,
        decide_eq_true_eq]
      exact ⟨j, by have := ((isBoundedPos_iff N x.1).mp x.2).1.1 j; simp [f]; omega⟩
    have hf_mono : StrictMono f := fun a b h ↦ Fin.lt_def.mpr (by
      have ha1 := ((isBoundedPos_iff N x.1).mp x.2).1.1 a
      have hb1 := ((isBoundedPos_iff N x.1).mp x.2).1.1 b
      have hab := ((isBoundedPos_iff N x.1).mp x.2).1.2 h
      change x.1 a - 1 < x.1 b - 1; omega)
    have hfi : S.orderEmbOfFin hS i = f i :=
      (congrFun (Finset.orderEmbOfFin_unique hS hf_mem hf_mono) i).symm
    change (S.orderEmbOfFin hS i).1 + 1 = x.1 i
    rw [hfi]
    have := ((isBoundedPos_iff N x.1).mp x.2).1.1 i; simp [f]; omega
  right_inv mid := by
    ext j
    let S := Finset.univ.filter fun j : Fin N ↦ mid.1 j = true
    let hS : S.card = k := (countTrue_eq_card mid.1).symm.trans mid.2
    change posIndicator N (fun i ↦ (S.orderEmbOfFin hS i).1 + 1) j = mid.1 j
    rw [Bool.eq_iff_iff]; simp only [posIndicator_apply, decide_eq_true_eq]; constructor
    · rintro ⟨i, hi⟩
      have hmem := Finset.orderEmbOfFin_mem S hS i
      have heq : S.orderEmbOfFin hS i = j := Fin.ext (by omega)
      have hmem' : j ∈ S := heq ▸ hmem
      exact (Finset.mem_filter.mp hmem').2
    · intro hj
      have hmem : j ∈ (S : Set (Fin N)) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [← Finset.range_orderEmbOfFin S hS] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, by rw [hi]⟩

/-- Vertex operator for a row tagged by `Fin k ⊕ Fin M` (`inl a` = `L'(u/z_a)`,
`inr m` = `L(u/v_m)`). -/
def rowSpecVerts (r α : K) {k M N : ℕ} (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K) :
    Fin k ⊕ Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) K
  | Sum.inl a => fun j ↦ lPrimeMatrix r α (uN j / zRt a)
  | Sum.inr m => fun j ↦ lMatrix r α (uN j / vRt m)

theorem rowSpecVerts_def (r α : K) {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K) :
    rowSpecVerts r α uN zRt vRt = fun
      | Sum.inl a => fun j ↦ lPrimeMatrix r α (uN j / zRt a)
      | Sum.inr m => fun j ↦ lMatrix r α (uN j / vRt m) := by rfl

/-- Partition function of an arbitrary vertical stack `xs` of `(rowTag, leftBC, rightBC)` rows. -/
def stackPartition (r α : K) {k M N : ℕ} (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool)) (botBC topBC : Fin N → Bool) : K :=
  rectPartition xs.length N
    (fun i j ↦ rowSpecVerts r α uN zRt vRt xs[i.1].1 j)
    (fun i ↦ xs[i.1].2.1) (fun i ↦ xs[i.1].2.2) botBC topBC

theorem stackPartition_def (r α : K) {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (xs : List ((Fin k ⊕ Fin M) × Bool × Bool)) (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt xs botBC topBC =
      rectPartition xs.length N
        (fun i j ↦ rowSpecVerts r α uN zRt vRt xs[i.1].1 j)
        (fun i ↦ xs[i.1].2.1) (fun i ↦ xs[i.1].2.2) botBC topBC := by rfl

/-- Row stack for the `(a, m)` remainder term in the right-tail branching rule (`F * G`). -/
def branchingFStack (k M : ℕ) (a : Fin k) (m : Fin M) :
    List ((Fin k ⊕ Fin M) × Bool × Bool) :=
  ((List.finRange k).take a.1).map (fun i ↦ (Sum.inl i, false, true)) ++
    ((List.finRange M).take m.1).map (fun j ↦ (Sum.inr j, false, false)) ++
    [(Sum.inl a, false, false), (Sum.inr m, false, true)] ++
    ((List.finRange M).drop (m.1 + 1)).map (fun j ↦ (Sum.inr j, false, false)) ++
    ((List.finRange k).drop (a.1 + 1)).map (fun i ↦ (Sum.inl i, false, true))

theorem branchingFStack_def (k M : ℕ) (a : Fin k) (m : Fin M) :
    branchingFStack k M a m =
      ((List.finRange k).take a.1).map (fun i ↦ (Sum.inl i, false, true)) ++
        ((List.finRange M).take m.1).map (fun j ↦ (Sum.inr j, false, false)) ++
        [(Sum.inl a, false, false), (Sum.inr m, false, true)] ++
        ((List.finRange M).drop (m.1 + 1)).map (fun j ↦ (Sum.inr j, false, false)) ++
        ((List.finRange k).drop (a.1 + 1)).map (fun i ↦ (Sum.inl i, false, true)) := by rfl

/-- Row stack for the `(a, m)` remainder term in the left-tail branching rule (`G * FT`). -/
def branchingFTStack (k M : ℕ) (a : Fin k) (m : Fin M) :
    List ((Fin k ⊕ Fin M) × Bool × Bool) :=
  ((List.finRange k).take a.1).map (fun i ↦ (Sum.inl i, true, false)) ++
    ((List.finRange M).take m.1).map (fun j ↦ (Sum.inr j, false, false)) ++
    [(Sum.inr m, true, false), (Sum.inl a, false, false)] ++
    ((List.finRange M).drop (m.1 + 1)).map (fun j ↦ (Sum.inr j, false, false)) ++
    ((List.finRange k).drop (a.1 + 1)).map (fun i ↦ (Sum.inl i, true, false))

theorem branchingFTStack_def (k M : ℕ) (a : Fin k) (m : Fin M) :
    branchingFTStack k M a m =
      ((List.finRange k).take a.1).map (fun i ↦ (Sum.inl i, true, false)) ++
        ((List.finRange M).take m.1).map (fun j ↦ (Sum.inr j, false, false)) ++
        [(Sum.inr m, true, false), (Sum.inl a, false, false)] ++
        ((List.finRange M).drop (m.1 + 1)).map (fun j ↦ (Sum.inr j, false, false)) ++
        ((List.finRange k).drop (a.1 + 1)).map (fun i ↦ (Sum.inl i, true, false)) := by rfl

private lemma list_getElem_append_eq {α γ : Type*} (f : α → γ) (xs ys : List α)
    (i : Fin (xs ++ ys).length) :
    f (xs ++ ys)[i.1] = Fin.append (fun a : Fin xs.length ↦ f xs[a.1])
      (fun b : Fin ys.length ↦ f ys[b.1]) (Fin.cast List.length_append i) := by
  by_cases hi : i.1 < xs.length
  · have hcast : Fin.cast List.length_append i = Fin.castAdd ys.length ⟨i.1, hi⟩ := rfl
    rw [hcast, Fin.append_left, List.getElem_append_left hi]
  · have hlt : i.1 - xs.length < ys.length := by
      have := Nat.lt_of_lt_of_eq i.isLt List.length_append; omega
    have hcast : Fin.cast List.length_append i =
        Fin.natAdd xs.length ⟨i.1 - xs.length, hlt⟩ := Fin.ext (by simp; omega)
    rw [hcast, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hi)]

private lemma stackPartition_append (r α : K) {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (xs ys : List ((Fin k ⊕ Fin M) × Bool × Bool)) (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt (xs ++ ys) botBC topBC =
      ∑ mid : Fin N → Bool,
        stackPartition r α uN zRt vRt xs mid topBC *
          stackPartition r α uN zRt vRt ys botBC mid := by
  simp only [stackPartition_def]
  rw [rectPartition_cast List.length_append _ _ _ _ _ _
    (fun i ↦ list_getElem_append_eq (fun e j ↦ rowSpecVerts r α uN zRt vRt e.1 j) xs ys i)
    (fun i ↦ list_getElem_append_eq (fun e ↦ e.2.1) xs ys i)
    (fun i ↦ list_getElem_append_eq (fun e ↦ e.2.2) xs ys i)
    botBC topBC, rectPartition_add]

private lemma stackPartition_two (r α : K) {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (r₁ r₂ : (Fin k ⊕ Fin M) × Bool × Bool) (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt [r₁, r₂] botBC topBC =
      ∑ mid : Fin N → Bool,
        rowTransfer N (rowSpecVerts r α uN zRt vRt r₁.1) r₁.2.1 r₁.2.2 mid topBC *
          rowTransfer N (rowSpecVerts r α uN zRt vRt r₂.1) r₂.2.1 r₂.2.2 botBC mid := by
  have hsp : [r₁, r₂] = [r₁] ++ [r₂] := rfl
  rw [hsp, stackPartition_append]
  simp only [stackPartition_def, List.length_singleton, rectPartition_one]
  rfl

private lemma stackPartition_swap {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N : ℕ} (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j, uN j ≠ 0) (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uN j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (pre post : List ((Fin k ⊕ Fin M) × Bool × Bool)) (a : Fin k) (m : Fin M)
    (botBC topBC : Fin N → Bool) :
    (stackPartition r α uN zRt vRt
        (pre ++ [(Sum.inl a, false, true), (Sum.inr m, false, false)] ++ post) botBC topBC =
      (couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        stackPartition r α uN zRt vRt
          (pre ++ [(Sum.inr m, false, false), (Sum.inl a, false, true)] ++ post) botBC topBC -
      (couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) * (vRt m / zRt a) *
        stackPartition r α uN zRt vRt
          (pre ++ [(Sum.inl a, false, false), (Sum.inr m, false, true)] ++ post) botBC topBC) ∧
    (stackPartition r α uN zRt vRt
        (pre ++ [(Sum.inr m, false, false), (Sum.inl a, true, false)] ++ post) botBC topBC =
      (couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        stackPartition r α uN zRt vRt
          (pre ++ [(Sum.inl a, true, false), (Sum.inr m, false, false)] ++ post) botBC topBC -
      (couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) * (vRt m / zRt a) *
        stackPartition r α uN zRt vRt
          (pre ++ [(Sum.inr m, true, false), (Sum.inl a, false, false)] ++ post)
          botBC topBC) := by
  simp only [stackPartition_append, stackPartition_two, rowSpecVerts_def]; constructor
  · have hsw := fun bot' top' ↦ twoRow_ybe_swap_right hr1 hr0 hα (hv m) (hz a) (hvz m a)
      N uN hu (fun j ↦ huv j m) bot' top'
    simp only [hsw, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hsw := fun bot' top' ↦ twoRow_ybe_swap_left hr1 hr0 hα (hv m) (hz a) (hvz m a)
      N uN hu (fun j ↦ huv j m) bot' top'
    simp only [hsw, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma list_cons_slice_map {β ι : Type*} (g : ι → β) (m : ι) (ys : List ι)
    (idx : Fin ys.length) (pre mid post : List β) :
    (pre ++ [g m]) ++ (ys.take idx.1).map g ++ mid ++ (ys.drop (idx.1 + 1)).map g ++ post =
      pre ++ ((m :: ys).take (idx.1 + 1)).map g ++ mid ++
        ((m :: ys).drop (idx.1 + 2)).map g ++ post := by
  simp [List.take_succ_cons, List.drop_succ_cons, List.append_assoc]

private lemma list_move_right {β ι₁ ι₂ : Type*}
    (Φ : List β → K) (f : ι₁ → β) (g : ι₂ → β) (err : ι₁ → ι₂ → List β) (c q : ι₁ → ι₂ → K)
    (hswap : ∀ pre post a m,
      Φ (pre ++ [f a, g m] ++ post) =
        c a m * Φ (pre ++ [g m, f a] ++ post) - c a m * q a m * Φ (pre ++ err a m ++ post))
    (pre post : List β) (a : ι₁) (ys : List ι₂) :
    Φ (pre ++ [f a] ++ ys.map g ++ post) =
      (∏ j : Fin ys.length, c a ys[j.1]) * Φ (pre ++ ys.map g ++ [f a] ++ post) -
      ∑ idx : Fin ys.length,
        (∏ j : Fin ys.length, if j.1 ≤ idx.1 then c a ys[j.1] else 1) * q a ys[idx.1] *
          Φ (pre ++ (ys.take idx.1).map g ++ err a ys[idx.1] ++
            (ys.drop (idx.1 + 1)).map g ++ post) := by
  induction ys generalizing pre with
  | nil => simp
  | cons m ys' ih =>
      have hl : pre ++ [f a] ++ (m :: ys').map g ++ post =
          pre ++ [f a, g m] ++ (ys'.map g ++ post) := by simp [List.append_assoc]
      have hm : pre ++ [g m, f a] ++ (ys'.map g ++ post) =
          (pre ++ [g m]) ++ [f a] ++ ys'.map g ++ post := by simp [List.append_assoc]
      have hr : (pre ++ [g m]) ++ ys'.map g ++ [f a] ++ post =
          pre ++ (m :: ys').map g ++ [f a] ++ post := by simp [List.append_assoc]
      rw [hl, hswap, hm, ih (pre ++ [g m]), hr]
      simp only [List.length_cons]
      have hp0 : (∏ j : Fin (ys'.length + 1),
          if j.1 ≤ (0 : Fin (ys'.length + 1)).1 then c a (m :: ys')[j.1] else 1) = c a m := by
        rw [Fin.prod_univ_succ]; simp
      have hps : ∀ idx : Fin ys'.length,
          (∏ j : Fin (ys'.length + 1),
            if j.1 ≤ idx.succ.1 then c a (m :: ys')[j.1] else 1) =
            c a m * ∏ j : Fin ys'.length, if j.1 ≤ idx.1 then c a ys'[j.1] else 1 := fun idx ↦ by
        rw [Fin.prod_univ_succ]
        simp only [List.getElem_cons_zero, Fin.val_zero, Nat.zero_le, ↓reduceIte]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 ≤ idx.1 <;> simp [Fin.val_succ, hj]
      have hprod : (∏ j : Fin (ys'.length + 1), c a (m :: ys')[j.1]) =
          c a m * ∏ j : Fin ys'.length, c a ys'[j.1] := by
        rw [Fin.prod_univ_succ]; rfl
      have hhead0 :
          (m :: ys').take (0 : Fin (ys'.length + 1)).1 = [] ∧
            (m :: ys').drop ((0 : Fin (ys'.length + 1)).1 + 1) = ys' := by simp
      rw [hprod, Fin.sum_univ_succ, hp0, hhead0.1, hhead0.2]
      simp only [Fin.val_zero, List.getElem_cons_zero, List.map_nil, List.append_nil]
      have htail : ∀ idx : Fin ys'.length,
          (∏ j : Fin (ys'.length + 1),
            if j.1 ≤ idx.succ.1 then c a (m :: ys')[j.1] else 1) * q a (m :: ys')[idx.succ.1] *
            Φ (pre ++ ((m :: ys').take idx.succ.1).map g ++ err a (m :: ys')[idx.succ.1] ++
              ((m :: ys').drop (idx.succ.1 + 1)).map g ++ post) =
          c a m * ((∏ j : Fin ys'.length, if j.1 ≤ idx.1 then c a ys'[j.1] else 1) *
            q a ys'[idx.1] * Φ ((pre ++ [g m]) ++ (ys'.take idx.1).map g ++ err a ys'[idx.1] ++
              (ys'.drop (idx.1 + 1)).map g ++ post)) := fun idx ↦ by
        rw [hps idx]; simp only [Fin.val_succ, List.getElem_cons_succ]
        rw [list_cons_slice_map]; ring
      simp_rw [htail, ← Finset.mul_sum, List.append_assoc]; ring

private lemma list_commute_right {β ι₁ ι₂ : Type*}
    (Φ : List β → K) (f : ι₁ → β) (g : ι₂ → β) (err : ι₁ → ι₂ → List β) (c q : ι₁ → ι₂ → K)
    (hswap : ∀ pre post a m,
      Φ (pre ++ [f a, g m] ++ post) =
        c a m * Φ (pre ++ [g m, f a] ++ post) - c a m * q a m * Φ (pre ++ err a m ++ post))
    (pre post : List β) (zs : List ι₁) (ys : List ι₂) :
    Φ (pre ++ zs.map f ++ ys.map g ++ post) =
      (∏ ia : Fin zs.length, ∏ j : Fin ys.length, c zs[ia.1] ys[j.1]) *
        Φ (pre ++ ys.map g ++ zs.map f ++ post) -
      ∑ ia : Fin zs.length, ∑ idx : Fin ys.length,
        (∏ ib : Fin zs.length,
            if ia.1 < ib.1 then ∏ j : Fin ys.length, c zs[ib.1] ys[j.1] else 1) *
          (∏ j : Fin ys.length, if j.1 ≤ idx.1 then c zs[ia.1] ys[j.1] else 1) *
          q zs[ia.1] ys[idx.1] *
          Φ (pre ++ (zs.take ia.1).map f ++ (ys.take idx.1).map g ++ err zs[ia.1] ys[idx.1] ++
            (ys.drop (idx.1 + 1)).map g ++ (zs.drop (ia.1 + 1)).map f ++ post) := by
  induction zs generalizing pre post with
  | nil => simp
  | cons a zs' ih =>
      have hl : pre ++ (a :: zs').map f ++ ys.map g ++ post =
          (pre ++ [f a]) ++ zs'.map f ++ ys.map g ++ post := by simp [List.append_assoc]
      have hm : (pre ++ [f a]) ++ ys.map g ++ zs'.map f ++ post =
          pre ++ [f a] ++ ys.map g ++ (zs'.map f ++ post) := by simp [List.append_assoc]
      have hr : pre ++ ys.map g ++ [f a] ++ (zs'.map f ++ post) =
          pre ++ ys.map g ++ (a :: zs').map f ++ post := by simp [List.append_assoc]
      rw [hl, ih (pre ++ [f a]) post, hm, list_move_right Φ f g err c q hswap, hr]
      simp only [List.length_cons]
      have hp0 : (∏ ib : Fin (zs'.length + 1),
          if (0 : Fin (zs'.length + 1)).1 < ib.1 then
            ∏ j : Fin ys.length, c (a :: zs')[ib.1] ys[j.1] else 1) =
          ∏ ib : Fin zs'.length, ∏ j : Fin ys.length, c zs'[ib.1] ys[j.1] := by
        rw [Fin.prod_univ_succ]; simp
      have hps : ∀ ia : Fin zs'.length,
          (∏ ib : Fin (zs'.length + 1),
            if ia.succ.1 < ib.1 then
              ∏ j : Fin ys.length, c (a :: zs')[ib.1] ys[j.1] else 1) =
            ∏ ib : Fin zs'.length,
              if ia.1 < ib.1 then ∏ j : Fin ys.length, c zs'[ib.1] ys[j.1] else 1 := fun ia ↦ by
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun ib _ ↦ ?_
        by_cases hb : ia.1 < ib.1 <;> simp [Fin.val_succ, hb]
      have hprod :
          (∏ ia : Fin (zs'.length + 1), ∏ j : Fin ys.length, c (a :: zs')[ia.1] ys[j.1]) =
          (∏ ib : Fin zs'.length, ∏ j : Fin ys.length, c zs'[ib.1] ys[j.1]) *
            ∏ j : Fin ys.length, c a ys[j.1] := by
        rw [Fin.prod_univ_succ, mul_comm]; rfl
      rw [hprod, Fin.sum_univ_succ]
      have hhead :
          (∑ idx : Fin ys.length,
            (∏ ib : Fin (zs'.length + 1), if (0 : Fin (zs'.length + 1)).1 < ib.1 then
                ∏ j : Fin ys.length, c (a :: zs')[ib.1] ys[j.1] else 1) *
              (∏ j : Fin ys.length,
                if j.1 ≤ idx.1 then c (a :: zs')[(0 : Fin (zs'.length + 1)).1] ys[j.1] else 1) *
              q (a :: zs')[(0 : Fin (zs'.length + 1)).1] ys[idx.1] *
              Φ (pre ++ ((a :: zs').take (0 : Fin (zs'.length + 1)).1).map f ++
                (ys.take idx.1).map g ++
                err (a :: zs')[(0 : Fin (zs'.length + 1)).1] ys[idx.1] ++
                (ys.drop (idx.1 + 1)).map g ++
                ((a :: zs').drop ((0 : Fin (zs'.length + 1)).1 + 1)).map f ++ post)) =
          (∏ ib : Fin zs'.length, ∏ j : Fin ys.length, c zs'[ib.1] ys[j.1]) *
            ∑ idx : Fin ys.length,
              (∏ j : Fin ys.length, if j.1 ≤ idx.1 then c a ys[j.1] else 1) * q a ys[idx.1] *
                Φ (pre ++ (ys.take idx.1).map g ++ err a ys[idx.1] ++
                  (ys.drop (idx.1 + 1)).map g ++ (zs'.map f ++ post)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [hp0]; simp [List.append_assoc]; ring
      have htail : ∀ ia : Fin zs'.length,
          (∑ idx : Fin ys.length,
            (∏ ib : Fin (zs'.length + 1), if ia.succ.1 < ib.1 then
                ∏ j : Fin ys.length, c (a :: zs')[ib.1] ys[j.1] else 1) *
              (∏ j : Fin ys.length, if j.1 ≤ idx.1 then c (a :: zs')[ia.succ.1] ys[j.1] else 1) *
              q (a :: zs')[ia.succ.1] ys[idx.1] *
              Φ (pre ++ ((a :: zs').take ia.succ.1).map f ++ (ys.take idx.1).map g ++
                err (a :: zs')[ia.succ.1] ys[idx.1] ++ (ys.drop (idx.1 + 1)).map g ++
                ((a :: zs').drop (ia.succ.1 + 1)).map f ++ post)) =
          ∑ idx : Fin ys.length,
            (∏ ib : Fin zs'.length, if ia.1 < ib.1 then
                ∏ j : Fin ys.length, c zs'[ib.1] ys[j.1] else 1) *
              (∏ j : Fin ys.length, if j.1 ≤ idx.1 then c zs'[ia.1] ys[j.1] else 1) *
              q zs'[ia.1] ys[idx.1] *
              Φ ((pre ++ [f a]) ++ (zs'.take ia.1).map f ++ (ys.take idx.1).map g ++
                err zs'[ia.1] ys[idx.1] ++ (ys.drop (idx.1 + 1)).map g ++
                (zs'.drop (ia.1 + 1)).map f ++ post) := fun ia ↦ by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [hps ia]; simp only [Fin.val_succ, List.getElem_cons_succ]
        have hs := list_cons_slice_map f a zs' ia pre
          ((ys.take idx.1).map g ++ err zs'[ia.1] ys[idx.1] ++ (ys.drop (idx.1 + 1)).map g) post
        simp only [List.append_assoc] at hs ⊢; rw [hs]
      rw [hhead]; simp_rw [htail]; ring

private lemma list_reverse_take_drop {α : Type*} (xs : List α) (i : Fin xs.length) :
    (xs.reverse.take (xs.length - 1 - i.1)).reverse = xs.drop (i.1 + 1) ∧
      (xs.reverse.drop ((xs.length - 1 - i.1) + 1)).reverse = xs.take i.1 := by
  have hi := i.isLt
  rw [List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse]
  exact ⟨congrArg (fun k ↦ xs.drop k) (by omega), congrArg (fun k ↦ xs.take k) (by omega)⟩

private lemma list_commute_left {β ι₁ ι₂ : Type*}
    (Φ : List β → K) (f : ι₁ → β) (g : ι₂ → β) (err : ι₁ → ι₂ → List β) (c q : ι₁ → ι₂ → K)
    (hswap : ∀ pre post a m,
      Φ (pre ++ [g m, f a] ++ post) =
        c a m * Φ (pre ++ [f a, g m] ++ post) - c a m * q a m * Φ (pre ++ err a m ++ post))
    (pre post : List β) (zs : List ι₁) (ys : List ι₂) :
    Φ (pre ++ ys.map g ++ zs.map f ++ post) =
      (∏ ia : Fin zs.length, ∏ j : Fin ys.length, c zs[ia.1] ys[j.1]) *
        Φ (pre ++ zs.map f ++ ys.map g ++ post) -
      ∑ ia : Fin zs.length, ∑ idx : Fin ys.length,
        (∏ ib : Fin zs.length,
            if ib.1 < ia.1 then ∏ j : Fin ys.length, c zs[ib.1] ys[j.1] else 1) *
          (∏ j : Fin ys.length, if idx.1 ≤ j.1 then c zs[ia.1] ys[j.1] else 1) *
          q zs[ia.1] ys[idx.1] *
          Φ (pre ++ (zs.take ia.1).map f ++ (ys.take idx.1).map g ++ err zs[ia.1] ys[idx.1] ++
            (ys.drop (idx.1 + 1)).map g ++ (zs.drop (ia.1 + 1)).map f ++ post) := by
  have hrev := list_commute_right (fun l ↦ Φ l.reverse) f g (fun a m ↦ (err a m).reverse) c q
    (fun p₁ p₂ a m ↦ by simpa [List.append_assoc] using hswap p₂.reverse p₁.reverse a m)
    post.reverse pre.reverse zs.reverse ys.reverse
  simp only [List.map_reverse, List.reverse_append, List.reverse_reverse, List.append_assoc]
    at hrev
  simp only [List.append_assoc]
  rw [hrev]
  let eZ : Fin zs.length ≃ Fin zs.reverse.length :=
    Fin.revPerm.trans (finCongr List.length_reverse.symm)
  let eY : Fin ys.length ≃ Fin ys.reverse.length :=
    Fin.revPerm.trans (finCongr List.length_reverse.symm)
  have heZ_val : ∀ ia : Fin zs.length, (eZ ia).1 = zs.length - 1 - ia.1 := fun ia ↦ by
    simp only [eZ, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]
    omega
  have heY_val : ∀ j : Fin ys.length, (eY j).1 = ys.length - 1 - j.1 := fun j ↦ by
    simp only [eY, Equiv.trans_apply, finCongr_apply, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]
    omega
  have heZ : ∀ ia : Fin zs.length, zs.reverse[(eZ ia).1] = zs[ia.1] := fun ia ↦ by
    simp_rw [heZ_val ia, List.getElem_reverse]; congr 1; omega
  have heY : ∀ j : Fin ys.length, ys.reverse[(eY j).1] = ys[j.1] := fun j ↦ by
    simp_rw [heY_val j, List.getElem_reverse]; congr 1; omega
  congr 1
  · congr 1
    exact (Fintype.prod_equiv eZ _ _ fun ia ↦
      Fintype.prod_equiv eY _ _ fun j ↦ by rw [heZ, heY]).symm
  · refine (Fintype.sum_equiv eZ _ _ fun ia ↦ Fintype.sum_equiv eY _ _ fun idx ↦ ?_).symm
    have hZlt : ∀ ib : Fin zs.length, (eZ ia).1 < (eZ ib).1 ↔ ib.1 < ia.1 := fun ib ↦ by
      rw [heZ_val ia, heZ_val ib]; have ha := ia.isLt; have hb := ib.isLt; omega
    have hYle : ∀ j : Fin ys.length, (eY j).1 ≤ (eY idx).1 ↔ idx.1 ≤ j.1 := fun j ↦ by
      rw [heY_val j, heY_val idx]; have hj := j.isLt; have hi := idx.isLt; omega
    have hp1 :
        (∏ ib : Fin zs.reverse.length, if (eZ ia).1 < ib.1 then
            ∏ j : Fin ys.reverse.length, c zs.reverse[ib.1] ys.reverse[j.1] else 1) =
          ∏ ib : Fin zs.length, if ib.1 < ia.1 then
            ∏ j : Fin ys.length, c zs[ib.1] ys[j.1] else 1 := by
      refine (Fintype.prod_equiv eZ _ _ fun ib ↦ ?_).symm
      by_cases h : ib.1 < ia.1
      · simp only [h, ↓reduceIte, (hZlt ib).mpr h]
        exact Fintype.prod_equiv eY (fun j ↦ c zs[ib.1] ys[j.1])
          (fun j ↦ c zs.reverse[(eZ ib).1] ys.reverse[j.1]) fun j ↦ by rw [heZ, heY]
      · simp only [h, ↓reduceIte, mt (hZlt ib).mp h]
    have hp2 :
        (∏ j : Fin ys.reverse.length, if j.1 ≤ (eY idx).1 then
            c zs.reverse[(eZ ia).1] ys.reverse[j.1] else 1) =
          ∏ j : Fin ys.length, if idx.1 ≤ j.1 then c zs[ia.1] ys[j.1] else 1 := by
      refine (Fintype.prod_equiv eY _ _ fun j ↦ ?_).symm
      by_cases h : idx.1 ≤ j.1
      · simp only [h, ↓reduceIte, (hYle j).mpr h, heZ, heY]
      · simp only [h, ↓reduceIte, mt (hYle j).mp h]
    have htdZ := list_reverse_take_drop zs ia
    have htdY := list_reverse_take_drop ys idx
    rw [hp1, hp2, heZ, heY, heZ_val ia, heY_val idx]
    simp only [← List.map_reverse, htdZ.1, htdZ.2, htdY.1, htdY.2]

private lemma stackPartition_map_inl {r α : K} {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (lBC rBC : Bool) (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt
        ((List.finRange k).map (fun a ↦ (Sum.inl a, lBC, rBC))) botBC topBC =
      rectPartition k N (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
        (fun _ ↦ lBC) (fun _ ↦ rBC) botBC topBC := by
  rw [stackPartition_def]
  have hlen : ((List.finRange k).map
      (fun a : Fin k ↦ ((Sum.inl a : Fin k ⊕ Fin M), lBC, rBC))).length = k := by simp
  refine rectPartition_cast hlen _ _ _ _ _ _ ?_ (fun _ ↦ by simp) (fun _ ↦ by simp) botBC topBC
  intro i; ext j
  have hi : ((List.finRange k).map
      (fun a : Fin k ↦ ((Sum.inl a : Fin k ⊕ Fin M), lBC, rBC)))[i.1] =
      (Sum.inl (Fin.cast hlen i), lBC, rBC) := by
    simp [Fin.ext_iff]
  simp [hi, rowSpecVerts_def]

private lemma stackPartition_map_inr {r α : K} {k M N : ℕ}
    (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (lBC rBC : Bool) (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt
        ((List.finRange M).map (fun m ↦ (Sum.inr m, lBC, rBC))) botBC topBC =
      rectPartition M N (fun m j ↦ lMatrix r α (uN j / vRt m))
        (fun _ ↦ lBC) (fun _ ↦ rBC) botBC topBC := by
  rw [stackPartition_def]
  have hlen : ((List.finRange M).map
      (fun m : Fin M ↦ ((Sum.inr m : Fin k ⊕ Fin M), lBC, rBC))).length = M := by simp
  refine rectPartition_cast hlen _ _ _ _ _ _ ?_ (fun _ ↦ by simp) (fun _ ↦ by simp) botBC topBC
  intro i; ext j
  have hi : ((List.finRange M).map
      (fun m : Fin M ↦ ((Sum.inr m : Fin k ⊕ Fin M), lBC, rBC)))[i.1] =
      (Sum.inr (Fin.cast hlen i), lBC, rBC) := by
    simp [Fin.ext_iff]
  simp [hi, rowSpecVerts_def]

/-- Finset of strictly increasing `k`-tuples in `{1, ..., N}`. -/
def boundedPosFinset (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N).filter fun x ↦
    ∀ i j : Fin k, i < j → x i < x j

@[simp]
theorem mem_boundedPosFinset (k N : ℕ) (x : Fin k → ℕ) :
    x ∈ boundedPosFinset k N ↔ IsBoundedPos N x := by
  simp only [boundedPosFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    isBoundedPos_iff]
  exact ⟨fun ⟨hb, hs⟩ ↦ ⟨⟨fun i ↦ (hb i).1, fun _ _ h ↦ hs _ _ h⟩, fun i ↦ (hb i).2⟩,
    fun ⟨⟨h1, hs⟩, hN⟩ ↦ ⟨fun i ↦ ⟨h1 i, hN i⟩, fun _ _ h ↦ hs h⟩⟩

private lemma sum_boundedPosFinset_eq_sum_countTrue {α : Type*} [AddCommMonoid α]
    (k N : ℕ) (f : (Fin N → Bool) → α) :
    (∑ x ∈ boundedPosFinset k N, f (posIndicator N x)) =
      ∑ mid : Fin N → Bool, if countTrue mid = k then f mid else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ posIndicator N x) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    (fun mid hmid ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (posIndicatorEquiv k N ⟨x, (mem_boundedPosFinset k N x).mp hx⟩).2
  · have hxy' : (posIndicatorEquiv k N ⟨x, (mem_boundedPosFinset k N x).mp hx⟩ :
        {mid : Fin N → Bool // countTrue mid = k}) =
        posIndicatorEquiv k N ⟨y, (mem_boundedPosFinset k N y).mp hy⟩ := Subtype.ext hxy
    exact congrArg Subtype.val ((posIndicatorEquiv k N).injective hxy')
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmid
    obtain ⟨⟨x, hx⟩, hxe⟩ := (posIndicatorEquiv k N).surjective ⟨mid, hmid⟩
    exact ⟨x, (mem_boundedPosFinset k N x).mpr hx, congrArg Subtype.val hxe⟩

private lemma stackPartition_commute_F {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N : ℕ} (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j, uN j ≠ 0) (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uN j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt
        ((List.finRange k).map (fun a ↦ (Sum.inl a, false, true)) ++
          (List.finRange M).map (fun m ↦ (Sum.inr m, false, false))) botBC topBC =
      (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        stackPartition r α uN zRt vRt
          ((List.finRange M).map (fun m ↦ (Sum.inr m, false, false)) ++
            (List.finRange k).map (fun a ↦ (Sum.inl a, false, true))) botBC topBC -
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a.1 < a'.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m'.1 ≤ m.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α uN zRt vRt (branchingFStack k M a m) botBC topBC := by
  have hcomm := list_commute_right
    (fun xs ↦ stackPartition r α uN zRt vRt xs botBC topBC)
    (fun a : Fin k ↦ (Sum.inl a, false, true))
    (fun m : Fin M ↦ (Sum.inr m, false, false))
    (fun a m ↦ [(Sum.inl a, false, false), (Sum.inr m, false, true)])
    (fun a m ↦ couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2)
    (fun a m ↦ vRt m / zRt a)
    (fun pre post a m ↦ (stackPartition_swap hr1 hr0 hα uN zRt vRt hu hz hv hvz huv
      pre post a m botBC topBC).1)
    [] [] (List.finRange k) (List.finRange M)
  simp only [List.nil_append, List.append_nil] at hcomm; rw [hcomm]
  let eK : Fin (List.finRange k).length ≃ Fin k :=
    ⟨Fin.cast List.length_finRange, Fin.cast List.length_finRange.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eM : Fin (List.finRange M).length ≃ Fin M :=
    ⟨Fin.cast List.length_finRange, Fin.cast List.length_finRange.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hprod :
      (∏ ia : Fin (List.finRange k).length, ∏ j : Fin (List.finRange M).length,
          couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2) =
        ∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2 := by
    rw [Fintype.prod_equiv eK _ (fun a ↦ ∏ m : Fin M,
      couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) (fun ia ↦
      Fintype.prod_equiv eM _ _ (fun j ↦ by simp [eK, eM])), Finset.prod_comm]
  have hsum :
      (∑ ia : Fin (List.finRange k).length, ∑ idx : Fin (List.finRange M).length,
        (∏ ib : Fin (List.finRange k).length, if ia.1 < ib.1 then
            ∏ j : Fin (List.finRange M).length,
              couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ib.1]) ^ 2) / α ^ 2
          else 1) *
          (∏ j : Fin (List.finRange M).length, if j.1 ≤ idx.1 then
              couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2
            else 1) *
          (vRt (List.finRange M)[idx.1] / zRt (List.finRange k)[ia.1]) *
          stackPartition r α uN zRt vRt
            (((List.finRange k).take ia.1).map (fun a ↦ (Sum.inl a, false, true)) ++
              ((List.finRange M).take idx.1).map (fun m ↦ (Sum.inr m, false, false)) ++
              [(Sum.inl (List.finRange k)[ia.1], false, false),
               (Sum.inr (List.finRange M)[idx.1], false, true)] ++
              ((List.finRange M).drop (idx.1 + 1)).map (fun m ↦ (Sum.inr m, false, false)) ++
              ((List.finRange k).drop (ia.1 + 1)).map (fun a ↦ (Sum.inl a, false, true)))
            botBC topBC) =
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a.1 < a'.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m'.1 ≤ m.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α uN zRt vRt (branchingFStack k M a m) botBC topBC := by
    refine Fintype.sum_equiv eK _ _ fun ia ↦ Fintype.sum_equiv eM _ _ fun idx ↦ ?_
    have hp1 : (∏ ib : Fin (List.finRange k).length, if ia.1 < ib.1 then
          ∏ j : Fin (List.finRange M).length,
            couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ib.1]) ^ 2) / α ^ 2
        else 1) =
        ∏ a' : Fin k, if (eK ia).1 < a'.1 then
          ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1 := by
      refine Fintype.prod_equiv eK _ _ fun ib ↦ ?_
      have he : (eK ib).1 = ib.1 := rfl; have ha : (eK ia).1 = ia.1 := rfl
      split_ifs with h1 h2 h2
      · exact Fintype.prod_equiv eM _ _ fun j ↦ by simp [eK, eM]
      · exact absurd h1 (by omega)
      · exact absurd h2 (by omega)
      · rfl
    have hp2 : (∏ j : Fin (List.finRange M).length, if j.1 ≤ idx.1 then
          couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2
        else 1) =
        ∏ m' : Fin M, if m'.1 ≤ (eM idx).1 then
          couplingF r ((vRt m' / zRt (eK ia)) ^ 2) / α ^ 2 else 1 :=
      Fintype.prod_equiv eM _ _ fun j ↦ by simp [eK, eM]
    rw [hp1, hp2]; simp only [List.getElem_finRange, Fin.eta, branchingFStack_def]; rfl
  rw [hprod, hsum]

private lemma stackPartition_commute_FT {r α : K}
    (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N : ℕ} (uN : Fin N → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j, uN j ≠ 0) (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j m, (uN j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (botBC topBC : Fin N → Bool) :
    stackPartition r α uN zRt vRt
        ((List.finRange M).map (fun m ↦ (Sum.inr m, false, false)) ++
          (List.finRange k).map (fun a ↦ (Sum.inl a, true, false))) botBC topBC =
      (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        stackPartition r α uN zRt vRt
          ((List.finRange k).map (fun a ↦ (Sum.inl a, true, false)) ++
            (List.finRange M).map (fun m ↦ (Sum.inr m, false, false))) botBC topBC -
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a'.1 < a.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m.1 ≤ m'.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α uN zRt vRt (branchingFTStack k M a m) botBC topBC := by
  have hcomm := list_commute_left
    (fun xs ↦ stackPartition r α uN zRt vRt xs botBC topBC)
    (fun a : Fin k ↦ (Sum.inl a, true, false))
    (fun m : Fin M ↦ (Sum.inr m, false, false))
    (fun a m ↦ [(Sum.inr m, true, false), (Sum.inl a, false, false)])
    (fun a m ↦ couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2)
    (fun a m ↦ vRt m / zRt a)
    (fun pre post a m ↦ (stackPartition_swap hr1 hr0 hα uN zRt vRt hu hz hv hvz huv
      pre post a m botBC topBC).2)
    [] [] (List.finRange k) (List.finRange M)
  simp only [List.nil_append, List.append_nil] at hcomm; rw [hcomm]
  let eK : Fin (List.finRange k).length ≃ Fin k :=
    ⟨Fin.cast List.length_finRange, Fin.cast List.length_finRange.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eM : Fin (List.finRange M).length ≃ Fin M :=
    ⟨Fin.cast List.length_finRange, Fin.cast List.length_finRange.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hprod :
      (∏ ia : Fin (List.finRange k).length, ∏ j : Fin (List.finRange M).length,
          couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2) =
        ∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2 := by
    rw [Fintype.prod_equiv eK _ (fun a ↦ ∏ m : Fin M,
      couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) (fun ia ↦
      Fintype.prod_equiv eM _ _ (fun j ↦ by simp [eK, eM])), Finset.prod_comm]
  have hsum :
      (∑ ia : Fin (List.finRange k).length, ∑ idx : Fin (List.finRange M).length,
        (∏ ib : Fin (List.finRange k).length, if ib.1 < ia.1 then
            ∏ j : Fin (List.finRange M).length,
              couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ib.1]) ^ 2) / α ^ 2
          else 1) *
          (∏ j : Fin (List.finRange M).length, if idx.1 ≤ j.1 then
              couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2
            else 1) *
          (vRt (List.finRange M)[idx.1] / zRt (List.finRange k)[ia.1]) *
          stackPartition r α uN zRt vRt
            (((List.finRange k).take ia.1).map (fun a ↦ (Sum.inl a, true, false)) ++
              ((List.finRange M).take idx.1).map (fun m ↦ (Sum.inr m, false, false)) ++
              [(Sum.inr (List.finRange M)[idx.1], true, false),
               (Sum.inl (List.finRange k)[ia.1], false, false)] ++
              ((List.finRange M).drop (idx.1 + 1)).map (fun m ↦ (Sum.inr m, false, false)) ++
              ((List.finRange k).drop (ia.1 + 1)).map (fun a ↦ (Sum.inl a, true, false)))
            botBC topBC) =
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a'.1 < a.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m.1 ≤ m'.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α uN zRt vRt (branchingFTStack k M a m) botBC topBC := by
    refine Fintype.sum_equiv eK _ _ fun ia ↦ Fintype.sum_equiv eM _ _ fun idx ↦ ?_
    have hp1 : (∏ ib : Fin (List.finRange k).length, if ib.1 < ia.1 then
          ∏ j : Fin (List.finRange M).length,
            couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ib.1]) ^ 2) / α ^ 2
        else 1) =
        ∏ a' : Fin k, if a'.1 < (eK ia).1 then
          ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1 := by
      refine Fintype.prod_equiv eK _ _ fun ib ↦ ?_
      have he : (eK ib).1 = ib.1 := rfl; have ha : (eK ia).1 = ia.1 := rfl
      split_ifs with h1 h2 h2
      · exact Fintype.prod_equiv eM _ _ fun j ↦ by simp [eK, eM]
      · exact absurd h1 (by omega)
      · exact absurd h2 (by omega)
      · rfl
    have hp2 : (∏ j : Fin (List.finRange M).length, if idx.1 ≤ j.1 then
          couplingF r ((vRt (List.finRange M)[j.1] / zRt (List.finRange k)[ia.1]) ^ 2) / α ^ 2
        else 1) =
        ∏ m' : Fin M, if (eM idx).1 ≤ m'.1 then
          couplingF r ((vRt m' / zRt (eK ia)) ^ 2) / α ^ 2 else 1 :=
      Fintype.prod_equiv eM _ _ fun j ↦ by simp [eK, eM]
    rw [hp1, hp2]; simp only [List.getElem_finRange, Fin.eta, branchingFTStack_def]; rfl
  rw [hprod, hsum]

/-- **Proposition 2.2 (finite-width branching rule for `F`, `thm:branching-rule`,
`eq:branching-rule`)**: finite-width identity on `N ≥ N₀` columns commuting `k` dotted `L'`-rows
across `M` undotted `L`-rows, with explicit remainder sum of `k * M` swapped row stacks. -/
theorem branching_rule_F_finite
    {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N₀ N : ℕ} (hN : N₀ ≤ N)
    (uRt : ℕ → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (hu : ∀ j, j < N → uRt (j + 1) ≠ 0)
    (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huv : ∀ j, j < N → ∀ m, (uRt (j + 1) / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (y : Fin k → ℕ) (hy : IsBoundedPos N₀ y) :
    (∑ x ∈ boundedPosFinset k N,
      partitionF r α uRt zRt x *
        partitionG r α (fun j : Fin N ↦ uRt (j.1 + 1)) vRt x y) =
    (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionF r α uRt zRt y -
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a.1 < a'.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m'.1 ≤ m.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt vRt
            (branchingFStack k M a m) (posIndicator N y) (fun _ ↦ false) := by
  let uN : Fin N → K := fun j ↦ uRt (j.1 + 1)
  have hLHS :
      (∑ x ∈ boundedPosFinset k N, partitionF r α uRt zRt x * partitionG r α uN vRt x y) =
        ∑ x ∈ boundedPosFinset k N,
          partitionFFinite r α uN zRt x * partitionG r α uN vRt x y := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsup : Finset.univ.sup x ≤ N := Finset.sup_le fun i _ ↦
      ((isBoundedPos_iff N x).mp ((mem_boundedPosFinset k N x).mp hx)).2 i
    rw [partitionF_eq_partitionFFinite_of_le r α uRt zRt x hsup]
  rw [hLHS]; simp only [partitionFFinite_def, partitionG_def]
  rw [sum_boundedPosFinset_eq_sum_countTrue k N (fun mid ↦
    rectPartition k N (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
        (fun _ ↦ false) (fun _ ↦ true) mid (fun _ ↦ false) *
      rectPartition M N (fun i j ↦ lMatrix r α (uN j / vRt i))
        (fun _ ↦ false) (fun _ ↦ false) (posIndicator N y) mid)]
  have hdrop :
      (∑ mid : Fin N → Bool,
        if countTrue mid = k then
          rectPartition k N (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
              (fun _ ↦ false) (fun _ ↦ true) mid (fun _ ↦ false) *
            rectPartition M N (fun i j ↦ lMatrix r α (uN j / vRt i))
              (fun _ ↦ false) (fun _ ↦ false) (posIndicator N y) mid
        else 0) =
      ∑ mid : Fin N → Bool,
        stackPartition r α uN zRt vRt
            ((List.finRange k).map (fun a ↦ (Sum.inl a, false, true))) mid (fun _ ↦ false) *
          stackPartition r α uN zRt vRt
            ((List.finRange M).map (fun m ↦ (Sum.inr m, false, false)))
            (posIndicator N y) mid := by
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    simp only [stackPartition_map_inl, stackPartition_map_inr]
    by_cases hc : countTrue mid = k
    · simp [hc]
    · simp only [hc, ↓reduceIte]; by_contra hne
      have hm0 : rectPartition k N (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
          (fun _ ↦ false) (fun _ ↦ true) mid (fun _ ↦ false) ≠ 0 :=
        fun h0 ↦ hne (by rw [h0, zero_mul])
      have hcnt := rectPartition_particle_count k N _
        (fun _ _ _ _ _ _ h ↦ lPrimeMatrix_boolNat_conserving h) _ _ _ _ hm0
      simp only [boolNat_false, boolNat_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, zero_add] at hcnt
      have hz0 : countTrue (fun _ : Fin N ↦ false) = 0 := by
        simp [countTrue]
      rw [hz0, add_zero] at hcnt
      exact hc hcnt
  rw [hdrop, ← stackPartition_append,
    stackPartition_commute_F hr1 hr0 hα uN zRt vRt
      (fun j ↦ hu j.1 j.2) hz hv hvz (fun j m ↦ huv j.1 j.2 m)]
  have hmain :
      stackPartition r α uN zRt vRt
          ((List.finRange M).map (fun m ↦ (Sum.inr m, false, false)) ++
            (List.finRange k).map (fun a ↦ (Sum.inl a, false, true)))
          (posIndicator N y) (fun _ ↦ false) =
        partitionF r α uRt zRt y := by
    rw [stackPartition_append]; simp_rw [stackPartition_map_inr, stackPartition_map_inl]
    have hr := fun mid ↦ rectPartition_empty_right false M N
      (fun m j ↦ lMatrix r α (uN j / vRt m)) (fun _ _ ↦ isParticleConserving_lMatrix r α _)
      (fun _ _ ↦ vertexEntry_lMatrix_empty r α _) (fun _ ↦ false) mid
    simp only [Bool.false_eq_true, ↓reduceIte, true_and] at hr
    simp_rw [hr]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [↓reduceIte, one_mul, ← partitionFFinite_def]
      exact partitionF_eq_partitionFFinite_of_le r α uRt zRt y
        (Finset.sup_le fun i _ ↦ (((isBoundedPos_iff N₀ y).mp hy).2 i).trans hN)
    · intro mid _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hmain]

/-- **Proposition 2.2 (finite-width dual branching rule for `FT`, `thm:branching-rule`,
`eq:branching-rule-T`)**: finite-width identity on `N₁ + N₀` columns with `N₁` left-extension
columns, commuting `k` dotted `L'`-rows across `M` undotted `L`-rows. -/
theorem branching_rule_FT_finite
    {r α : K} (hr1 : 1 - r ^ 2 ≠ 0) (hr0 : r ≠ 0) (hα : α ≠ 0)
    {k M N₁ N₀ : ℕ}
    (uLeft : Fin N₁ → K) (u₀ : Fin N₀ → K) (zRt : Fin k → K) (vRt : Fin M → K)
    (huL : ∀ j, uLeft j ≠ 0) (hu0 : ∀ j, u₀ j ≠ 0)
    (hz : ∀ a, zRt a ≠ 0) (hv : ∀ m, vRt m ≠ 0)
    (hvz : ∀ m a, 1 - (vRt m / zRt a) ^ 2 ≠ 0)
    (huvL : ∀ j m, (uLeft j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (huv0 : ∀ j m, (u₀ j / vRt m) ^ 2 - r ^ 2 ≠ 0)
    (x : Fin k → ℕ) (hx : IsBoundedPos N₀ x) :
    (∑ y ∈ boundedPosFinset k (N₁ + N₀),
      partitionG r α (Fin.append uLeft u₀) vRt (fun i ↦ N₁ + x i) y *
        partitionFTFinite r α (Fin.append uLeft u₀) zRt y) =
    (∏ m : Fin M, ∏ a : Fin k, couplingF r ((vRt m / zRt a) ^ 2) / α ^ 2) *
        partitionFTFinite r α u₀ zRt x -
      ∑ a : Fin k, ∑ m : Fin M,
        (∏ a' : Fin k, if a'.1 < a.1 then
            ∏ m' : Fin M, couplingF r ((vRt m' / zRt a') ^ 2) / α ^ 2 else 1) *
          (∏ m' : Fin M, if m.1 ≤ m'.1 then
              couplingF r ((vRt m' / zRt a) ^ 2) / α ^ 2 else 1) *
          (vRt m / zRt a) *
          stackPartition r α (Fin.append uLeft u₀) zRt vRt
            (branchingFTStack k M a m) (fun _ ↦ false)
            (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)) := by
  let uN := Fin.append uLeft u₀
  have hu : ∀ j, uN j ≠ 0 := fun j ↦ Fin.addCases (fun i ↦ by simpa [uN] using huL i)
    (fun i ↦ by simpa [uN] using hu0 i) j
  have huv : ∀ j m, (uN j / vRt m) ^ 2 - r ^ 2 ≠ 0 := fun j m ↦ Fin.addCases
    (fun i ↦ by simpa [uN] using huvL i m) (fun i ↦ by simpa [uN] using huv0 i m) j
  simp only [partitionG_def, partitionFTFinite_def]
  rw [sum_boundedPosFinset_eq_sum_countTrue k (N₁ + N₀) (fun mid ↦
    rectPartition M (N₁ + N₀) (fun i j ↦ lMatrix r α (uN j / vRt i))
        (fun _ ↦ false) (fun _ ↦ false) mid (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)) *
      rectPartition k (N₁ + N₀) (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
        (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) mid)]
  have hdrop :
      (∑ mid : Fin (N₁ + N₀) → Bool,
        if countTrue mid = k then
          rectPartition M (N₁ + N₀) (fun i j ↦ lMatrix r α (uN j / vRt i))
              (fun _ ↦ false) (fun _ ↦ false) mid
              (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)) *
            rectPartition k (N₁ + N₀) (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
              (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) mid
        else 0) =
      ∑ mid : Fin (N₁ + N₀) → Bool,
        stackPartition r α uN zRt vRt
            ((List.finRange M).map (fun m ↦ (Sum.inr m, false, false)))
            mid (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)) *
          stackPartition r α uN zRt vRt
            ((List.finRange k).map (fun a ↦ (Sum.inl a, true, false)))
            (fun _ ↦ false) mid := by
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    simp only [stackPartition_map_inl, stackPartition_map_inr]
    by_cases hc : countTrue mid = k
    · simp [hc]
    · simp only [hc, ↓reduceIte]; by_contra hne
      have hm0 : rectPartition k (N₁ + N₀) (fun i j ↦ lPrimeMatrix r α (uN j / zRt i))
          (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ false) mid ≠ 0 :=
        fun h0 ↦ hne (by rw [h0, mul_zero])
      have hcnt := rectPartition_particle_count k (N₁ + N₀) _
        (fun _ _ _ _ _ _ h ↦ lPrimeMatrix_boolNat_conserving h) _ _ _ _ hm0
      simp only [boolNat_false, boolNat_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, zero_add] at hcnt
      have hz0 : countTrue (fun _ : Fin (N₁ + N₀) ↦ false) = 0 := by
        simp [countTrue]
      rw [hz0, add_zero] at hcnt
      exact hc hcnt.symm
  rw [hdrop, ← stackPartition_append,
    stackPartition_commute_FT hr1 hr0 hα uN zRt vRt hu hz hv hvz huv]
  have hmain :
      stackPartition r α uN zRt vRt
          ((List.finRange k).map (fun a ↦ (Sum.inl a, true, false)) ++
            (List.finRange M).map (fun m ↦ (Sum.inr m, false, false)))
          (fun _ ↦ false) (posIndicator (N₁ + N₀) (fun i ↦ N₁ + x i)) =
        partitionFTFinite r α u₀ zRt x := by
    rw [stackPartition_append]; simp_rw [stackPartition_map_inl, stackPartition_map_inr]
    have hl := fun mid ↦ rectPartition_empty_left false M (N₁ + N₀)
      (fun m j ↦ lMatrix r α (uN j / vRt m)) (fun _ _ ↦ isParticleConserving_lMatrix r α _)
      (fun _ _ ↦ vertexEntry_lMatrix_empty r α _) (fun _ ↦ false) mid
    simp only [Bool.false_eq_true, ↓reduceIte, true_and] at hl; simp_rw [hl]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [↓reduceIte, mul_one, ← partitionFTFinite_def]
      exact partitionFTFinite_left_extend r α uLeft u₀ zRt x ((isBoundedPos_iff N₀ x).mp hx).1.1
    · intro mid _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hmain, partitionFTFinite_def]

end BranchingFinite

end Papers.arxiv_2606_22004

end
