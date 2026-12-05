module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, Kang-Yu Wang, Yi-ning Wang,
   "Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions",
   arXiv:2606.19696, https://arxiv.org/abs/2606.19696. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19696.FrobeniusSide
public import Papers.arxiv_2606_19696.MexSide

import Mathlib.Data.Int.Interval
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Main Identities Relating Two-Colored Frobenius Partitions and Bipartition Mex Sums

This module formalizes Corollary 3.4 of *Two-colored generalized Frobenius partitions and
minimal-excludant sums over bipartitions* (`arXiv:2606.19696`):
- `cpsi_two_zero_eq_two_mul_sigmaMex2`: `cψ_{2, 0}(n) = 2 * σmex_2(n)` for all `n ≥ 0`.
- `cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2`: `cψ_{2, 1}(n) = 2 * σmex_2(n) - E_2(n)` for all
  `n ≥ 0` (together with the subtraction-free form `cpsi_two_one_add_E2`).
- Concrete small-weight witnesses at `n = 0, 1, 2` and explicit non-degenerate inhabitants of
  `ColoredFrobeniusPartition 2 0 2`, `ColoredFrobeniusPartition 2 1 2`, and `Bipartition 2`.

## Main declarations
- `cpsi_two_zero_eq_two_mul_sigmaMex2`
- `cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2`
- `cpsi_two_one_add_E2`
- `small_values_witness`, `nontrivial_objects_witness`

## Source correspondence
Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).
- `\label{cor.main.identities}`: `cpsi_two_zero_eq_two_mul_sigmaMex2`,
  `cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_19696

/-- **Main identity for `(2, 0)`-colored Frobenius partitions**:
for all `n ≥ 0`, `cψ_{2, 0}(n) = 2 * σmex_2(n)`. -/
theorem cpsi_two_zero_eq_two_mul_sigmaMex2 (n : ℕ) :
    cpsi 2 0 n = 2 * sigmaMex2 n :=
  (cpsi_two_zero_eq_finsum_p2Int n).trans (two_mul_sigmaMex2_eq_finsum_p2Int n).symm

/-- **Main identity for `(2, 1)`-colored Frobenius partitions**:
for all `n ≥ 0`, `cψ_{2, 1}(n) = 2 * σmex_2(n) - E_2(n)`. -/
theorem cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2 (n : ℕ) :
    cpsi 2 1 n = 2 * sigmaMex2 n - E2 n :=
  (cpsi_two_one_eq_finsum_p2Int n).trans (two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int n).symm

/-- Subtraction-free additive form of the `(2, 1)` identity:
`cψ_{2, 1}(n) + E_2(n) = 2 * σmex_2(n)` for all `n ≥ 0`. -/
theorem cpsi_two_one_add_E2 (n : ℕ) :
    cpsi 2 1 n + E2 n = 2 * sigmaMex2 n := by
  have hle : E2 n ≤ 2 * sigmaMex2 n := (E2_le_sigmaMex2 n).trans (by omega)
  rw [cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2, Nat.sub_add_cancel hle]

private theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have hne : Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
    intro h
    have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.count 2) h
    simp [Nat.Partition.indiscrete_parts] at hc
  have hmem : ∀ p : Nat.Partition 2,
      p = Nat.Partition.indiscrete 2 ∨ p = TauCeti.Nat.Partition.ones 2 := by
    intro p
    by_cases h2 : 2 ∈ p.parts
    · left
      ext
      rw [Nat.Partition.indiscrete_parts (by decide)]
      obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem h2
      have hsum := congrArg Multiset.sum hr
      rw [p.parts_sum, Multiset.sum_cons] at hsum
      have hr0 : r = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have hxpos := p.parts_pos (hr ▸ Multiset.mem_cons_of_mem hx)
        have hxle := Multiset.le_sum_of_mem hx
        omega
      rw [hr, hr0]; rfl
    · right
      have hall : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
        have hxpos := p.parts_pos hx
        have hxle := Multiset.le_sum_of_mem hx
        rw [p.parts_sum] at hxle
        have hne2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
        omega
      have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      have hsum := congrArg Multiset.sum hrep
      rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact Nat.Partition.ext (by rw [TauCeti.Nat.Partition.ones_parts, hrep, ← hsum])
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) =
      {Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext p; simp [hmem p]
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

private theorem p2_small : p2 0 = 1 ∧ p2 1 = 2 ∧ p2 2 = 5 := by
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := card_partition_two
  refine ⟨?_, ?_, ?_⟩
  · rw [p2_eq_sum_card_partition, Fin.sum_univ_one]; simp
  · rw [p2_eq_sum_card_partition, Fin.sum_univ_two]; simp
  · rw [p2_eq_sum_card_partition, Fin.sum_univ_three]; simp [hp2]

/-- Concrete small-weight witness at `n = 0, 1, 2` verifying exact values of `p_2`, `cψ_{2,0}`,
`cψ_{2,1}`, `σmex_2`, and `E_2`. -/
theorem small_values_witness :
    p2 0 = 1 ∧ p2 1 = 2 ∧ p2 2 = 5 ∧
    cpsi 2 0 0 = 2 ∧ cpsi 2 1 0 = 1 ∧ sigmaMex2 0 = 1 ∧ E2 0 = 1 ∧
    cpsi 2 0 1 = 4 ∧ cpsi 2 1 1 = 4 ∧ sigmaMex2 1 = 2 ∧ E2 1 = 0 ∧
    cpsi 2 0 2 = 12 ∧ cpsi 2 1 2 = 9 ∧ sigmaMex2 2 = 6 ∧ E2 2 = 3 := by
  obtain ⟨hp0, hp1, hp2⟩ := p2_small
  have hi0 : p2Int 0 = 1 := by simpa using (p2Int_ofNat 0).trans hp0
  have hi1 : p2Int 1 = 2 := by simpa using (p2Int_ofNat 1).trans hp1
  have hi2 : p2Int 2 = 5 := by simpa using (p2Int_ofNat 2).trans hp2
  have hsum_tri : ∀ n : ℕ, n ≤ 2 →
      (∑ᶠ d : ℤ, p2Int ((n : ℤ) - d * (d + 1))) =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2, p2Int ((n : ℤ) - d * (d + 1)) := by
    intro n hn
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    have hle : d * (d + 1) ≤ (n : ℤ) := by
      by_contra hgt; exact hd (p2Int_of_neg (by omega))
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  have hsum_sq : ∀ n : ℕ, n ≤ 2 →
      (∑ᶠ d : ℤ, p2Int ((n : ℤ) - d ^ 2)) =
        ∑ d ∈ Finset.Icc (-2 : ℤ) 2, p2Int ((n : ℤ) - d ^ 2) := by
    intro n hn
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    have hle : d ^ 2 ≤ (n : ℤ) := by
      by_contra hgt; exact hd (p2Int_of_neg (by omega))
    exact Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  have hIcc : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
  have hc20_0 : cpsi 2 0 0 = 2 := by
    rw [cpsi_two_zero_eq_finsum_p2Int, hsum_tri 0 (by omega), hIcc]
    simp [hi0]
  have hc21_0 : cpsi 2 1 0 = 1 := by
    rw [cpsi_two_one_eq_finsum_p2Int, hsum_sq 0 (by omega), hIcc]
    simp [hi0]
  have hc20_1 : cpsi 2 0 1 = 4 := by
    rw [cpsi_two_zero_eq_finsum_p2Int, hsum_tri 1 (by omega), hIcc]
    simp [hi1]
  have hc21_1 : cpsi 2 1 1 = 4 := by
    rw [cpsi_two_one_eq_finsum_p2Int, hsum_sq 1 (by omega), hIcc]
    simp [hi0, hi1]
  have hc20_2 : cpsi 2 0 2 = 12 := by
    rw [cpsi_two_zero_eq_finsum_p2Int, hsum_tri 2 (by omega), hIcc]
    simp [hi0, hi2]
  have hc21_2 : cpsi 2 1 2 = 9 := by
    rw [cpsi_two_one_eq_finsum_p2Int, hsum_sq 2 (by omega), hIcc]
    simp [hi1, hi2]
  have hs0 := cpsi_two_zero_eq_two_mul_sigmaMex2 0
  have he0 := cpsi_two_one_add_E2 0
  have hs1 := cpsi_two_zero_eq_two_mul_sigmaMex2 1
  have he1 := cpsi_two_one_add_E2 1
  have hs2 := cpsi_two_zero_eq_two_mul_sigmaMex2 2
  have he2 := cpsi_two_one_add_E2 2
  exact ⟨hp0, hp1, hp2, hc20_0, hc21_0, by omega, by omega,
    hc20_1, hc21_1, by omega, by omega, hc20_2, hc21_2, by omega, by omega⟩

/-- Concrete non-degenerate objects witness: explicit `(2, 0)`- and `(2, 1)`-colored Frobenius
partitions of weight `2` using both colors, together with bipartitions of `2` attaining equal and
unequal component minimal excludants. -/
theorem nontrivial_objects_witness :
    (∃ P : ColoredFrobeniusPartition 2 0 2, P.top.length = 1 ∧ P.bot.length = 2) ∧
    (∃ Q : ColoredFrobeniusPartition 2 1 2, Q.top.length = 1 ∧ Q.bot.length = 1) ∧
    (∃ π : Bipartition 2, π.2.1.mex = 2 ∧ π.2.2.mex = 2 ∧ mex2 π = 2) ∧
    (∃ π : Bipartition 2, π.2.1.mex = 2 ∧ π.2.2.mex = 1 ∧ mex2 π = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨[toLex (0, (1 : Fin 2))], [toLex (1, (0 : Fin 2)), toLex (0, (1 : Fin 2))],
      by simp, ?_, by norm_num, by simp⟩, rfl, rfl⟩
    exact List.pairwise_pair.mpr
      ((Prod.Lex.toLex_lt_toLex (x := (0, (1 : Fin 2))) (y := (1, (0 : Fin 2)))).mpr
        (Or.inl Nat.zero_lt_one))
  · exact ⟨⟨[toLex (1, (1 : Fin 2))], [toLex (0, (0 : Fin 2))],
      by simp, by simp, by norm_num, by simp⟩, rfl, rfl⟩
  · refine ⟨⟨⟨1, by omega⟩, (Nat.Partition.indiscrete 1, Nat.Partition.indiscrete 1)⟩, ?_⟩
    have hm1 : (Nat.Partition.indiscrete 1).mex = 2 := by
      rw [Nat.Partition.mex_eq_iff]
      refine ⟨by omega, by simp, fun t h1 h2 ↦ ?_⟩
      have : t = 1 := by omega
      subst this; simp
    exact ⟨hm1, hm1, by rw [mex2_def, hm1, min_self]⟩
  · refine ⟨⟨⟨2, by omega⟩, (TauCeti.Nat.Partition.ones 2, Nat.Partition.indiscrete 0)⟩, ?_⟩
    have hm1 : (TauCeti.Nat.Partition.ones 2).mex = 2 := by
      rw [Nat.Partition.mex_eq_iff]
      refine ⟨by omega, ?_, fun t h1 h2 ↦ ?_⟩
      · simp [TauCeti.Nat.Partition.ones_parts]
      · have : t = 1 := by omega
        subst this; simp [TauCeti.Nat.Partition.ones_parts]
    have hm0 : (Nat.Partition.indiscrete 0).mex = 1 := by
      rw [Nat.Partition.mex_eq_iff]
      exact ⟨by omega, by simp, fun _ _ _ ↦ by omega⟩
    exact ⟨hm1, hm0, by rw [mex2_def, hm1, hm0]; decide⟩

end Papers.arxiv_2606_19696
