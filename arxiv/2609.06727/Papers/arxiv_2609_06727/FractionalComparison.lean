module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.RadialParseval

import PaperLib.Analysis.DiscreteFractional.CesaroKernel
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.MeanInequalities
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fractional-Difference Tangent Bounds and Finite-Rank Spectral Comparisons

This module establishes the concavity tangent inequality for `x ↦ x^β` at `s(p)`, the Loewner
tangent dominance for `T_n(s^β)`, the explicit rank-one boundary discrepancy of
`(Smat n 1)ᵀ Smat n 1` against `poissonTridiag n`, and the uniform finite-rank spectral upper and
lower comparisons of `(Smat n d)ᵀ * Smat n d` for arbitrary `d > 0`, all verified under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.rpow_le_tangent_symbolS`: concavity tangent inequality
  `x^β ≤ (1 - β) s(p)^β + β s(p)^(β - 1) x` for `0 < β ≤ 1`, `p ∈ (0, π)`, `x ≥ 0`.
- `Papers.arxiv_2609_06727.toeplitz_rpow_le_tangent`: Toeplitz Loewner bound
  `Matrix.realToeplitzSymbol n (· ^ β) ≤ (1 - β) s(p)^β I + β s(p)^(β - 1) poissonTridiag n`.
- `Papers.arxiv_2609_06727.Smat_one_transpose_mul_self`: exact boundary identity relating
  `(Smat n 1)ᵀ * Smat n 1` to `poissonTridiag n` minus a rank-one corner matrix.
- `Papers.arxiv_2609_06727.Smat_gram_upper_rank_le` and
  `Papers.arxiv_2609_06727.Smat_gram_lower_rank_le`: uniform bounded-rank comparisons of
  `(Smat n d)ᵀ * Smat n d` with polynomials and rational functions of `poissonTridiag n`.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`), Appendix B.2:
- Finite-rank fractional-difference comparison supporting Lemma B.4 (`\label{thm_aux_trace_approx}`,
  `manu.tex` L1978--2040).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Complex Finset MeasureTheory Matrix
open scoped Real MatrixOrder

private lemma isHermitian_poissonTridiag_local (n : ℕ) : (poissonTridiag n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_poissonTridiag n

/-- Concavity tangent inequality for `x ↦ x ^ β` (`0 < β ≤ 1`) at `s(p)` (`p ∈ (0, π)`):
`x ^ β ≤ (1 - β) * s(p) ^ β + β * s(p) ^ (β - 1) * x` for all `x ≥ 0`. -/
theorem rpow_le_tangent_symbolS {β p x : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hp0 : 0 < p) (hp1 : p < Real.pi) (hx : 0 ≤ x) :
    x ^ β ≤ (1 - β) * symbolS p ^ β + β * symbolS p ^ (β - 1) * x := by
  have hsp : 0 < symbolS p := by
    rw [symbolS_def]
    have hcos : Real.cos p < 1 := by
      have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hp0.le, hp1.le⟩ hp0
      simpa [Real.cos_zero] using hlt
    linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ1) hβ0.le
    zero_le_one (div_nonneg hx hsp.le) (by ring)
  rw [Real.one_rpow, one_mul, Real.div_rpow hx hsp.le] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hsp β).le
  have hcancel : x ^ β / symbolS p ^ β * symbolS p ^ β = x ^ β :=
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsp β).ne'
  have hrhs : ((1 - β) * 1 + β * (x / symbolS p)) * symbolS p ^ β =
      (1 - β) * symbolS p ^ β + β * symbolS p ^ (β - 1) * x := by
    have hpow : symbolS p ^ (β - 1) = symbolS p ^ β / symbolS p := by
      rw [Real.rpow_sub hsp, Real.rpow_one]
    rw [hpow]; ring
  linarith

private lemma realToeplitzSymbol_mono {n : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hi₁ : IntervalIntegrable g₁ volume (-Real.pi) Real.pi)
    (hi₂ : IntervalIntegrable g₂ volume (-Real.pi) Real.pi)
    (hle : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, g₁ u ≤ g₂ u) :
    Matrix.realToeplitzSymbol n g₁ ≤ Matrix.realToeplitzSymbol n g₂ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_realToeplitzSymbol n g₂).sub
    (Matrix.isHermitian_realToeplitzSymbol n g₁), fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
    Matrix.dotProduct_mulVec_realToeplitzSymbol n hi₁ x,
    Matrix.dotProduct_mulVec_realToeplitzSymbol n hi₂ x]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hP_cont : Continuous fun u : ℝ ↦ ‖Matrix.trigPoly (fun j ↦ (x j : ℂ)) u‖ ^ 2 :=
    (Matrix.continuous_trigPoly _).norm.pow 2
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hi₁.mul_continuousOn hP_cont.continuousOn) (hi₂.mul_continuousOn hP_cont.continuousOn)
    fun u hu ↦ mul_le_mul_of_nonneg_right (hle u hu) (sq_nonneg _)

private lemma realToeplitzSymbol_affine_symbolS (n : ℕ) (a b : ℝ) :
    Matrix.realToeplitzSymbol n (fun u ↦ a + b * symbolS u) =
      a • 1 + b • poissonTridiag n := by
  have hs_cont : Continuous symbolS := by
    rw [show symbolS = fun u ↦ 2 * (1 - Real.cos u) from funext symbolS_def]
    exact continuous_const.mul (continuous_const.sub Real.continuous_cos)
  have hf_eq : (fun u ↦ a + b * symbolS u) = (fun _ ↦ a) + b • symbolS := rfl
  rw [hf_eq, Matrix.realToeplitzSymbol_add n intervalIntegrable_const
      ((hs_cont.const_smul b).intervalIntegrable _ _),
    Matrix.realToeplitzSymbol_const, Matrix.realToeplitzSymbol_smul,
    realToeplitzSymbol_symbolS]

/-- Toeplitz Loewner concavity tangent upper bound for `T_n(s^β)` (`0 ≤ β ≤ 1`). -/
theorem toeplitz_rpow_le_tangent (n : ℕ) {β p : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hp0 : 0 < p) (hp1 : p < Real.pi) :
    Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ β) ≤
      ((1 - β) * symbolS p ^ β) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (β * symbolS p ^ (β - 1)) • poissonTridiag n := by
  by_cases h0 : β = 0
  · subst h0
    simp only [Real.rpow_zero, sub_zero, one_mul, zero_mul, zero_smul, add_zero, one_smul]
    rw [Matrix.realToeplitzSymbol_const]
    simp
  · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm h0)
    rw [← realToeplitzSymbol_affine_symbolS]
    have hs_cont : Continuous symbolS := by
      rw [show symbolS = fun u ↦ 2 * (1 - Real.cos u) from funext symbolS_def]
      exact continuous_const.mul (continuous_const.sub Real.continuous_cos)
    refine realToeplitzSymbol_mono
      ((hs_cont.rpow_const fun _ ↦ Or.inr hβ0).intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul hs_cont)).intervalIntegrable _ _)
      fun u _ ↦ rpow_le_tangent_symbolS hβpos hβ1 hp0 hp1 (by
        rw [symbolS_def]; linarith [Real.cos_le_one u])

private lemma Smat_one_apply_explicit (n : ℕ) (a b : Fin n) :
    Smat n 1 a b = if a = b then 1 else if b.1 + 1 = a.1 then -1 else 0 := by
  rw [Smat_apply, fracKernel_eq_cesaroKernel, DiscreteFractional.cesaroKernel_neg_one]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : b.1 + 1 = a.1
    · have hle : b ≤ a := by rw [Fin.le_def]; omega
      have hsub : a.1 - b.1 = 1 := by omega
      simp [h1, h2, hle, hsub]
    · by_cases hle : b ≤ a
      · have hne0 : a.1 - b.1 ≠ 0 := fun h0 ↦ h1 (Fin.ext (by rw [Fin.le_def] at hle; omega))
        have hne1 : a.1 - b.1 ≠ 1 := fun h0 ↦ h2 (by rw [Fin.le_def] at hle; omega)
        simp [h1, h2, hle, hne0, hne1]
      · simp [h1, h2, hle]

/-- Explicit identity `(Smat n 1)ᵀ * Smat n 1 = poissonTridiag n - E_{nn}`, where `E_{nn}` has
`1` solely in its bottom-right `(n - 1, n - 1)` entry. -/
theorem Smat_one_transpose_mul_self (n : ℕ) :
    (Smat n 1)ᵀ * Smat n 1 =
      poissonTridiag n -
        Matrix.of fun i j : Fin n ↦ if i.1 + 1 = n ∧ j.1 + 1 = n then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, poissonTridiag_apply, Matrix.of_apply]
  have hterm : ∀ k : Fin n, (Smat n 1)ᵀ i k * Smat n 1 k j =
      (if k = i then 1 else if i.1 + 1 = k.1 then -1 else 0) *
        (if k = j then 1 else if j.1 + 1 = k.1 then -1 else 0) := fun k ↦ by
    rw [Matrix.transpose_apply, Smat_one_apply_explicit, Smat_one_apply_explicit]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    have hsplit : ∀ k : Fin n,
        (if k = i then (1 : ℝ) else if i.1 + 1 = k.1 then -1 else 0) *
          (if k = i then 1 else if i.1 + 1 = k.1 then -1 else 0) =
        (if k = i then 1 else 0) + (if i.1 + 1 = k.1 then 1 else 0) := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp
      · by_cases hki1 : i.1 + 1 = k.1 <;> simp [hki, hki1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hlast : i.1 + 1 = n
    · have hzero : ∑ k : Fin n, (if i.1 + 1 = k.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have : i.1 + 1 ≠ k.1 := by have := k.isLt; omega
          simp [this]
      rw [hzero]; simp [hlast]; ring
    · have hlt : i.1 + 1 < n := by have := i.isLt; omega
      let i' : Fin n := ⟨i.1 + 1, hlt⟩
      have hone : ∑ k : Fin n, (if i.1 + 1 = k.1 then (1 : ℝ) else 0) = 1 := by
        have : ∀ k : Fin n,
            (if i.1 + 1 = k.1 then (1 : ℝ) else 0) = if k = i' then 1 else 0 := fun k ↦ by
          by_cases h : k = i'
          · subst h; simp [i']
          · have : i.1 + 1 ≠ k.1 := fun heq ↦ h (Fin.ext (by dsimp [i']; omega))
            simp [h, this]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hone]; simp [hlast]; ring
  · have hijv : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases h1 : i.1 + 1 = j.1
    · have hterm' : ∀ k : Fin n,
          (if k = i then (1 : ℝ) else if i.1 + 1 = k.1 then -1 else 0) *
            (if k = j then 1 else if j.1 + 1 = k.1 then -1 else 0) =
          if k = j then -1 else 0 := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj
          have hne : k ≠ i := fun h ↦ hij h.symm
          simp [hne, h1]
        · by_cases hki : k = i
          · subst hki
            have hne2 : j.1 + 1 ≠ k.1 := by omega
            simp [hkj, hne2]
          · have hne1 : i.1 + 1 ≠ k.1 := fun heq ↦ hkj (Fin.ext (by omega))
            simp [hki, hkj, hne1]
      simp_rw [hterm', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hnl : ¬ (i.1 + 1 = n ∧ j.1 + 1 = n) := by have := j.isLt; omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hijv h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (Or.inl h1)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnl h).elim, sub_zero]
    · by_cases h2 : j.1 + 1 = i.1
      · have hterm' : ∀ k : Fin n,
            (if k = i then (1 : ℝ) else if i.1 + 1 = k.1 then -1 else 0) *
              (if k = j then 1 else if j.1 + 1 = k.1 then -1 else 0) =
            if k = i then -1 else 0 := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [hij, h2]
          · by_cases hkj : k = j
            · subst hkj
              have hne1 : i.1 + 1 ≠ k.1 := by omega
              simp [hki, hne1]
            · have hne2 : j.1 + 1 ≠ k.1 := fun heq ↦ hki (Fin.ext (by omega))
              simp [hki, hkj, hne2]
        simp_rw [hterm', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hnl : ¬ (i.1 + 1 = n ∧ j.1 + 1 = n) := by have := i.isLt; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hijv h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (Or.inr h2)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnl h).elim, sub_zero]
      · have hzero : ∀ k : Fin n,
            (if k = i then (1 : ℝ) else if i.1 + 1 = k.1 then -1 else 0) *
              (if k = j then 1 else if j.1 + 1 = k.1 then -1 else 0) = 0 := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [hij, h2]
          · by_cases hi1 : i.1 + 1 = k.1
            · have hkj : k ≠ j := fun h ↦ h1 (by rw [← h]; exact hi1)
              have hj1 : j.1 + 1 ≠ k.1 := fun h ↦ hijv (by omega)
              simp [hki, hi1, hkj, hj1]
            · simp [hki, hi1]
        simp_rw [hzero, Finset.sum_const_zero]
        have hnl : ¬ (i.1 + 1 = n ∧ j.1 + 1 = n) := fun ⟨ha, hb⟩ ↦ hijv (by omega)
        have h12 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by tauto
        rw [ite_eq_right_iff.mpr fun h ↦ (hijv h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h12 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnl h).elim, sub_zero]

private lemma rank_neg_local {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (-M).rank ≤ M.rank := by
  have h : -M = (-1 : Matrix (Fin n) (Fin n) ℝ) * M := by simp
  conv_lhs => rw [h]
  exact Matrix.rank_mul_le_right (-1 : Matrix (Fin n) (Fin n) ℝ) M

private lemma rank_sub_le_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact (Matrix.rank_add_le A (-B)).trans (Nat.add_le_add_left (rank_neg_local B) A.rank)

private lemma rank_Smat_one_transpose_mul_self_sub_poisson (n : ℕ) :
    ((Smat n 1)ᵀ * Smat n 1 - poissonTridiag n).rank ≤ 1 := by
  rw [Smat_one_transpose_mul_self]
  let E : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j : Fin n ↦ if i.1 + 1 = n ∧ j.1 + 1 = n then 1 else 0
  have hsub : poissonTridiag n - E - poissonTridiag n = -E := by abel
  rw [hsub]
  refine (rank_neg_local E).trans ?_
  by_cases hn : n = 0
  · subst hn; exact (Matrix.rank_le_card_height E).trans (by simp)
  · let last : Fin n := ⟨n - 1, by omega⟩
    have hsupp : Function.support E.row ⊆ ({last} : Finset (Fin n)) := by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hi; ext j
      have : i.1 + 1 ≠ n := fun h ↦ hne (Fin.ext (by dsimp [last]; omega))
      simp [E, this]
    exact (Matrix.rank_le_card_of_support_subset E {last} hsupp).trans (by simp)

private lemma rank_comm_Smat_one_poisson (n : ℕ) :
    (Smat n 1 * poissonTridiag n - poissonTridiag n * Smat n 1).rank ≤ 2 := by
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Smat n 1 * poissonTridiag n - poissonTridiag n * Smat n 1
  have hrow_zero : ∀ i j : Fin n, i.1 ≠ 0 → i.1 + 1 ≠ n → C i j = 0 := fun i j hi0 hin ↦ by
    change (Smat n 1 * poissonTridiag n) i j - (poissonTridiag n * Smat n 1) i j = 0
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let ip : Fin n := ⟨i.1 - 1, by omega⟩
    let isuc : Fin n := ⟨i.1 + 1, by have := i.isLt; omega⟩
    have hL : ∑ k : Fin n, Smat n 1 i k * poissonTridiag n k j =
        poissonTridiag n i j - poissonTridiag n ip j := by
      have hterm : ∀ k : Fin n, Smat n 1 i k * poissonTridiag n k j =
          (if k = i then poissonTridiag n i j else 0) +
            (if k = ip then -poissonTridiag n ip j else 0) := fun k ↦ by
        rw [Smat_one_apply_explicit]
        by_cases hki : k = i
        · subst hki
          have hne : k ≠ ip := fun h ↦ by
            have := congrArg Fin.val h; dsimp [ip] at this; omega
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne]; ring
        · by_cases hkip : k = ip
          · subst hkip
            have hne' : i ≠ ip := fun h ↦ hki h.symm
            have h1 : ip.1 + 1 = i.1 := by dsimp [ip]; omega
            rw [ite_eq_right hne', ite_eq_left h1, ite_eq_right hki, ite_eq_left rfl]; ring
          · have h1 : k.1 + 1 ≠ i.1 := fun h ↦ hkip (Fin.ext (by dsimp [ip]; omega))
            have hne' : i ≠ k := fun h ↦ hki h.symm
            rw [ite_eq_right hne', ite_eq_right h1, ite_eq_right hki, ite_eq_right hkip]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hR : ∑ k : Fin n, poissonTridiag n i k * Smat n 1 k j =
        2 * Smat n 1 i j - Smat n 1 ip j - Smat n 1 isuc j := by
      have hterm : ∀ k : Fin n, poissonTridiag n i k * Smat n 1 k j =
          (if k = i then 2 * Smat n 1 i j else 0) +
            (if k = isuc then -Smat n 1 isuc j else 0) +
            (if k = ip then -Smat n 1 ip j else 0) := fun k ↦ by
        rw [poissonTridiag_apply]
        by_cases hki : k = i
        · subst hki
          have h1 : k ≠ isuc := fun h ↦ by
            have := congrArg Fin.val h; dsimp [isuc] at this; omega
          have h2 : k ≠ ip := fun h ↦ by
            have := congrArg Fin.val h; dsimp [ip] at this; omega
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]; ring
        · by_cases hkis : k = isuc
          · subst hkis
            have h1 : i.1 ≠ isuc.1 := by dsimp [isuc]; omega
            have h2 : i.1 + 1 = isuc.1 := by dsimp [isuc]
            have h3 : isuc ≠ ip := fun h ↦ by
              have := congrArg Fin.val h; dsimp [isuc, ip] at this; omega
            rw [ite_eq_right h1, ite_eq_left (Or.inl h2), ite_eq_right hki, ite_eq_left rfl,
              ite_eq_right h3]; ring
          · by_cases hkip : k = ip
            · subst hkip
              have h1 : i.1 ≠ ip.1 := by dsimp [ip]; omega
              have h2 : i.1 + 1 ≠ ip.1 := by dsimp [ip]; omega
              have h3 : ip.1 + 1 = i.1 := by dsimp [ip]; omega
              rw [ite_eq_right h1, ite_eq_left (Or.inr h3), ite_eq_right hki, ite_eq_right hkis,
                ite_eq_left rfl]; ring
            · have h1 : i.1 ≠ k.1 := fun h ↦ hki (Fin.ext h.symm)
              have h2 : i.1 + 1 ≠ k.1 := fun h ↦ hkis (Fin.ext h.symm)
              have h3 : k.1 + 1 ≠ i.1 := fun h ↦ hkip (Fin.ext (by dsimp [ip]; omega))
              have h23 : ¬ (i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) := not_or.mpr ⟨h2, h3⟩
              rw [ite_eq_right h1, ite_eq_right h23, ite_eq_right hki, ite_eq_right hkis,
                ite_eq_right hkip]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hL, hR]
    rw [poissonTridiag_apply, poissonTridiag_apply, Smat_one_apply_explicit,
      Smat_one_apply_explicit, Smat_one_apply_explicit]
    simp only [Fin.ext_iff]
    dsimp [ip, isuc]
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hi_lt : i.1 + 1 < n := by have := i.isLt; omega
    split_ifs <;> (try omega) <;> norm_num
  by_cases hn : n = 0
  · subst hn; exact (Matrix.rank_le_card_height C).trans (by simp)
  · let i0 : Fin n := ⟨0, by omega⟩
    let iN : Fin n := ⟨n - 1, by omega⟩
    let S : Finset (Fin n) := {i0, iN}
    have hsupp : Function.support C.row ⊆ (S : Set (Fin n)) := by
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      by_contra hnot
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hnot
      have hi0 : i.1 ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have hin : i.1 + 1 ≠ n := fun h ↦ hnot.2 (Fin.ext (by dsimp [iN]; omega))
      apply hi; ext j; exact hrow_zero i j hi0 hin
    exact (Matrix.rank_le_card_of_support_subset C S hsupp).trans Finset.card_le_two

private lemma rank_comm_Smat_nat_poisson (n m : ℕ) :
    (Smat n (m : ℝ) * poissonTridiag n - poissonTridiag n * Smat n (m : ℝ)).rank ≤ 2 * m := by
  rw [← Smat_pow_nat]
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Smat n 1 ^ (k + 1) * poissonTridiag n -
        poissonTridiag n * Smat n 1 ^ (k + 1) =
        (Smat n 1 ^ k * (Smat n 1 * poissonTridiag n - poissonTridiag n * Smat n 1)) +
        ((Smat n 1 ^ k * poissonTridiag n - poissonTridiag n * Smat n 1 ^ k) * Smat n 1) := by
      rw [pow_succ]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hsplit]
    have h1 : (Smat n 1 ^ k *
        (Smat n 1 * poissonTridiag n - poissonTridiag n * Smat n 1)).rank ≤ 2 :=
      (Matrix.rank_mul_le_right _ _).trans (rank_comm_Smat_one_poisson n)
    have h2 : ((Smat n 1 ^ k * poissonTridiag n - poissonTridiag n * Smat n 1 ^ k) *
        Smat n 1).rank ≤ 2 * k :=
      (Matrix.rank_mul_le_left _ _).trans ih
    exact (Matrix.rank_add_le _ _).trans (by omega)

private lemma rank_Smat_nat_transpose_mul_self_sub_poisson_pow (n ℓ : ℕ) :
    ((Smat n (ℓ : ℝ))ᵀ * Smat n (ℓ : ℝ) - poissonTridiag n ^ ℓ).rank ≤ 2 * ℓ ^ 2 + ℓ := by
  induction ℓ with
  | zero => simp [Smat_zero]
  | succ m ih =>
    have hSm : Smat n ((m + 1 : ℕ) : ℝ) = Smat n 1 * Smat n (m : ℝ) := by
      rw [← Smat_pow_nat, ← Smat_pow_nat, pow_succ']
    have hsplit : (Smat n ((m + 1 : ℕ) : ℝ))ᵀ * Smat n ((m + 1 : ℕ) : ℝ) -
          poissonTridiag n ^ (m + 1) =
        ((Smat n (m : ℝ))ᵀ * ((Smat n 1)ᵀ * Smat n 1 - poissonTridiag n) * Smat n (m : ℝ)) +
        ((Smat n (m : ℝ))ᵀ *
          (poissonTridiag n * Smat n (m : ℝ) - Smat n (m : ℝ) * poissonTridiag n)) +
        (((Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) - poissonTridiag n ^ m) * poissonTridiag n) := by
      rw [hSm, Matrix.transpose_mul, pow_succ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hsplit]
    have h1 : ((Smat n (m : ℝ))ᵀ * ((Smat n 1)ᵀ * Smat n 1 - poissonTridiag n) *
        Smat n (m : ℝ)).rank ≤ 1 :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (rank_Smat_one_transpose_mul_self_sub_poisson n))
    have h2 : ((Smat n (m : ℝ))ᵀ *
        (poissonTridiag n * Smat n (m : ℝ) - Smat n (m : ℝ) * poissonTridiag n)).rank ≤
        2 * m := by
      refine (Matrix.rank_mul_le_right _ _).trans ?_
      rw [show poissonTridiag n * Smat n (m : ℝ) - Smat n (m : ℝ) * poissonTridiag n =
          -(Smat n (m : ℝ) * poissonTridiag n - poissonTridiag n * Smat n (m : ℝ)) by abel]
      exact (rank_neg_local _).trans (rank_comm_Smat_nat_poisson n m)
    have h3 : (((Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) - poissonTridiag n ^ m) *
        poissonTridiag n).rank ≤ 2 * m ^ 2 + m :=
      (Matrix.rank_mul_le_left _ _).trans ih
    have h123 : _ ≤ (1 + 2 * m) + (2 * m ^ 2 + m) :=
      (Matrix.rank_add_le _ _).trans ((Nat.add_le_add (Matrix.rank_add_le _ _) le_rfl).trans
        (Nat.add_le_add (Nat.add_le_add h1 h2) h3))
    refine h123.trans ?_
    nlinarith

private lemma rank_Smat_nat_transpose_mul_poisson_mul_sub (n ℓ : ℕ) :
    ((Smat n (ℓ : ℝ))ᵀ * poissonTridiag n * Smat n (ℓ : ℝ) -
      poissonTridiag n ^ (ℓ + 1)).rank ≤ 2 * ℓ ^ 2 + 3 * ℓ := by
  have hsplit : (Smat n (ℓ : ℝ))ᵀ * poissonTridiag n * Smat n (ℓ : ℝ) -
      poissonTridiag n ^ (ℓ + 1) =
      ((Smat n (ℓ : ℝ))ᵀ *
        (poissonTridiag n * Smat n (ℓ : ℝ) - Smat n (ℓ : ℝ) * poissonTridiag n)) +
      (((Smat n (ℓ : ℝ))ᵀ * Smat n (ℓ : ℝ) - poissonTridiag n ^ ℓ) * poissonTridiag n) := by
    rw [pow_succ]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hsplit]
  have h1 : ((Smat n (ℓ : ℝ))ᵀ *
      (poissonTridiag n * Smat n (ℓ : ℝ) - Smat n (ℓ : ℝ) * poissonTridiag n)).rank ≤ 2 * ℓ := by
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    rw [show poissonTridiag n * Smat n (ℓ : ℝ) - Smat n (ℓ : ℝ) * poissonTridiag n =
        -(Smat n (ℓ : ℝ) * poissonTridiag n - poissonTridiag n * Smat n (ℓ : ℝ)) by abel]
    exact (rank_neg_local _).trans (rank_comm_Smat_nat_poisson n ℓ)
  have h2 : (((Smat n (ℓ : ℝ))ᵀ * Smat n (ℓ : ℝ) - poissonTridiag n ^ ℓ) *
      poissonTridiag n).rank ≤ 2 * ℓ ^ 2 + ℓ :=
    (Matrix.rank_mul_le_left _ _).trans (rank_Smat_nat_transpose_mul_self_sub_poisson_pow n ℓ)
  exact (Matrix.rank_add_le _ _).trans (by omega)

private lemma isHermitian_poisson_pow (n k : ℕ) : (poissonTridiag n ^ k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_pow, (isSymm_poissonTridiag n).eq]

/-- Upper finite-rank comparison for `A = (Smat n d)ᵀ * Smat n d` (`d > 0`):
writing `ℓ = ⌈d⌉₊ - 1` and `β = d - ℓ ∈ (0, 1]`, for every `p ∈ (0, π)` there exists a symmetric
matrix `E` of rank bounded solely in terms of `d` such that
`A ≤ ((1 - β) s(p)^β) • P^ℓ + (β s(p)^(β - 1)) • P^(ℓ + 1) + E`. -/
theorem Smat_gram_upper_rank_le {d : ℝ} (hd : 0 < d) :
    let ℓ : ℕ := Nat.ceil d - 1
    let β : ℝ := d - (ℓ : ℝ)
    ∃ r_up : ℕ, ∀ (n : ℕ) {p : ℝ}, 0 < p → p < Real.pi →
      ∃ E : Matrix (Fin n) (Fin n) ℝ, E.IsHermitian ∧ E.rank ≤ r_up ∧
        (Smat n d)ᵀ * Smat n d ≤
          ((1 - β) * symbolS p ^ β) • poissonTridiag n ^ ℓ +
            (β * symbolS p ^ (β - 1)) • poissonTridiag n ^ (ℓ + 1) + E := by
  intro ℓ β
  have hceil_pos : 1 ≤ Nat.ceil d := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd).ne'
  have hβ0 : 0 < β := by
    dsimp [β, ℓ]
    have hlt : ((Nat.ceil d - 1 : ℕ) : ℝ) < d := by
      rcases Nat.eq_or_lt_of_le hceil_pos with h1 | hgt
      · rw [← h1]; simp [hd]
      · exact (Nat.lt_ceil.mp (by omega : Nat.ceil d - 1 < Nat.ceil d)).trans_le (le_rfl)
    linarith
  have hβ1 : β ≤ 1 := by
    dsimp [β, ℓ]
    have hle : d ≤ (Nat.ceil d : ℝ) := Nat.le_ceil d
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]; linarith
  refine ⟨(2 * ℓ ^ 2 + ℓ) + (2 * ℓ ^ 2 + 3 * ℓ), fun n p hp0 hp1 ↦ ?_⟩
  let a : ℝ := (1 - β) * symbolS p ^ β
  let b : ℝ := β * symbolS p ^ (β - 1)
  let E₁ : Matrix (Fin n) (Fin n) ℝ :=
    (Smat n (ℓ : ℝ))ᵀ * Smat n (ℓ : ℝ) - poissonTridiag n ^ ℓ
  let E₂ : Matrix (Fin n) (Fin n) ℝ :=
    (Smat n (ℓ : ℝ))ᵀ * poissonTridiag n * Smat n (ℓ : ℝ) - poissonTridiag n ^ (ℓ + 1)
  refine ⟨a • E₁ + b • E₂, ?_, ?_, ?_⟩
  · have hE₁ : E₁.IsHermitian :=
      (posDef_Smat_transpose_mul_self n (ℓ : ℝ)).isHermitian.sub (isHermitian_poisson_pow n ℓ)
    have hE₂ : E₂.IsHermitian := by
      have h1 : ((Smat n (ℓ : ℝ))ᴴ * poissonTridiag n * Smat n (ℓ : ℝ)).IsHermitian :=
        Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_poissonTridiag_local n)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      exact h1.sub (isHermitian_poisson_pow n (ℓ + 1))
    exact (hE₁.smul (star_trivial _)).add (hE₂.smul (star_trivial _))
  · have hr1 : (a • E₁).rank ≤ 2 * ℓ ^ 2 + ℓ := by
      have : a • E₁ = (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * E₁ := by simp
      rw [this]
      exact (Matrix.rank_mul_le_right _ _).trans
        (rank_Smat_nat_transpose_mul_self_sub_poisson_pow n ℓ)
    have hr2 : (b • E₂).rank ≤ 2 * ℓ ^ 2 + 3 * ℓ := by
      have : b • E₂ = (b • (1 : Matrix (Fin n) (Fin n) ℝ)) * E₂ := by simp
      rw [this]
      exact (Matrix.rank_mul_le_right _ _).trans
        (rank_Smat_nat_transpose_mul_poisson_mul_sub n ℓ)
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add hr1 hr2)
  · have hd_eq : Smat n d = Smat n β * Smat n (ℓ : ℝ) := by
      rw [Smat_mul]; congr 1; dsimp [β]; ring
    have hstep1 : (Smat n β)ᵀ * Smat n β ≤ a • 1 + b • poissonTridiag n :=
      (Smat_transpose_mul_self_le_realToeplitzSymbol n hβ0.le).trans
        (toeplitz_rpow_le_tangent n hβ0.le hβ1 hp0 hp1)
    have hcong : (Smat n (ℓ : ℝ))ᵀ * ((Smat n β)ᵀ * Smat n β) * Smat n (ℓ : ℝ) ≤
        (Smat n (ℓ : ℝ))ᵀ * (a • 1 + b • poissonTridiag n) * Smat n (ℓ : ℝ) := by
      rw [Matrix.le_iff] at hstep1 ⊢
      have hc := hstep1.conjTranspose_mul_mul_same (Smat n (ℓ : ℝ))
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc] using hc
    have hlhs : (Smat n d)ᵀ * Smat n d =
        (Smat n (ℓ : ℝ))ᵀ * ((Smat n β)ᵀ * Smat n β) * Smat n (ℓ : ℝ) := by
      rw [hd_eq, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    have hrhs : (Smat n (ℓ : ℝ))ᵀ * (a • 1 + b • poissonTridiag n) * Smat n (ℓ : ℝ) =
        a • poissonTridiag n ^ ℓ + b • poissonTridiag n ^ (ℓ + 1) + (a • E₁ + b • E₂) := by
      dsimp [E₁, E₂]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_sub]
      abel
    rwa [← hlhs, hrhs] at hcong

/-- Lower finite-rank comparison for `A = (Smat n d)ᵀ * Smat n d` (`d > 0`):
writing `m = ⌈d⌉₊` and `α = m - d ∈ [0, 1)`, for every `p ∈ (0, π)` and
`M_α(p) = ((1 - α) s(p)^α) • 1 + (α s(p)^(α - 1)) • poissonTridiag n`, there exists a symmetric
matrix `E` of rank bounded solely in terms of `d` such that
`poissonTridiag n ^ m * M_α(p)⁻¹ - E ≤ A`. -/
theorem Smat_gram_lower_rank_le {d : ℝ} (hd : 0 < d) :
    let m : ℕ := Nat.ceil d
    let α : ℝ := (m : ℝ) - d
    ∃ r_lo : ℕ, ∀ (n : ℕ) {p : ℝ}, 0 < p → p < Real.pi →
      let Mα : Matrix (Fin n) (Fin n) ℝ :=
        ((1 - α) * symbolS p ^ α) • 1 + (α * symbolS p ^ (α - 1)) • poissonTridiag n
      Mα.PosDef ∧
        ∃ E : Matrix (Fin n) (Fin n) ℝ, E.IsHermitian ∧ E.rank ≤ r_lo ∧
          poissonTridiag n ^ m * Mα⁻¹ - E ≤ (Smat n d)ᵀ * Smat n d := by
  intro m α
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd).ne'
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.le_ceil d)
  have hα1 : α < 1 := by
    dsimp [α, m]
    rcases Nat.eq_or_lt_of_le hm_pos with h1 | hgt
    · rw [show (Nat.ceil d : ℝ) = 1 from by exact_mod_cast h1.symm]; linarith
    · have hlt : ((Nat.ceil d - 1 : ℕ) : ℝ) < d := Nat.lt_ceil.mp (by omega)
      rw [Nat.cast_sub hm_pos, Nat.cast_one] at hlt; linarith
  refine ⟨(2 * m ^ 2 + m) + 2 * m, fun n p hp0 hp1 ↦ ?_⟩
  intro Mα
  have hMα_ge : Smat n α * (Smat n α)ᵀ ≤ Mα :=
    (Smat_mul_transpose_le_realToeplitzSymbol n hα0).trans
      (toeplitz_rpow_le_tangent n hα0 hα1.le hp0 hp1)
  have hSα_pd : (Smat n α * (Smat n α)ᵀ).PosDef := posDef_Smat_mul_transpose n α
  have hMα_pd : Mα.PosDef := by
    have hsym_M : Mα.IsHermitian := by
      dsimp [Mα]
      exact (Matrix.isHermitian_one.smul (star_trivial _)).add
        ((isHermitian_poissonTridiag_local n).smul (star_trivial _))
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsym_M, fun x hx ↦ ?_⟩
    have hdiff : (Mα - Smat n α * (Smat n α)ᵀ).PosSemidef := Matrix.le_iff.mp hMα_ge
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hSα_pd).2 hx
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff).2 x
    rw [Matrix.sub_mulVec, dotProduct_sub] at h2
    linarith
  refine ⟨hMα_pd, ?_⟩
  have hinv_le : Mα⁻¹ ≤ (fracMatrix n α)ᵀ * fracMatrix n α := by
    rw [← inv_Smat_mul_transpose]
    exact hSα_pd.inv_le_inv hMα_ge
  have hd_eq : fracMatrix n α * Smat n (m : ℝ) = Smat n d := by
    rw [Smat_def, Smat_def, fracMatrix_mul]; congr 1; dsimp [α]; ring
  have hcong : (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ) ≤ (Smat n d)ᵀ * Smat n d := by
    have h1 : (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ) ≤
        (Smat n (m : ℝ))ᵀ * ((fracMatrix n α)ᵀ * fracMatrix n α) * Smat n (m : ℝ) := by
      rw [Matrix.le_iff] at hinv_le ⊢
      have hc := hinv_le.conjTranspose_mul_mul_same (Smat n (m : ℝ))
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc] using hc
    have hrhs : (Smat n (m : ℝ))ᵀ * ((fracMatrix n α)ᵀ * fracMatrix n α) * Smat n (m : ℝ) =
        (Smat n d)ᵀ * Smat n d := by
      calc (Smat n (m : ℝ))ᵀ * ((fracMatrix n α)ᵀ * fracMatrix n α) * Smat n (m : ℝ)
          = (fracMatrix n α * Smat n (m : ℝ))ᵀ * (fracMatrix n α * Smat n (m : ℝ)) := by
            rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = (Smat n d)ᵀ * Smat n d := by rw [hd_eq]
    rwa [hrhs] at h1
  have hcomm_M : poissonTridiag n ^ m * Mα⁻¹ = Mα⁻¹ * poissonTridiag n ^ m := by
    have hcomm1 : poissonTridiag n ^ m * Mα = Mα * poissonTridiag n ^ m := by
      dsimp [Mα]
      simp [Matrix.mul_add, Matrix.add_mul, ← pow_succ, ← pow_succ']
    have hunit : IsUnit Mα := hMα_pd.isUnit
    have hinv_l : Mα⁻¹ * Mα = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hinv_r : Mα * Mα⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc poissonTridiag n ^ m * Mα⁻¹
        = (Mα⁻¹ * Mα) * poissonTridiag n ^ m * Mα⁻¹ := by rw [hinv_l, Matrix.one_mul]
      _ = Mα⁻¹ * (Mα * poissonTridiag n ^ m) * Mα⁻¹ := by simp [Matrix.mul_assoc]
      _ = Mα⁻¹ * (poissonTridiag n ^ m * Mα) * Mα⁻¹ := by rw [hcomm1]
      _ = Mα⁻¹ * poissonTridiag n ^ m * (Mα * Mα⁻¹) := by simp [Matrix.mul_assoc]
      _ = Mα⁻¹ * poissonTridiag n ^ m := by rw [hinv_r, Matrix.mul_one]
  let E : Matrix (Fin n) (Fin n) ℝ :=
    poissonTridiag n ^ m * Mα⁻¹ - (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ)
  refine ⟨E, ?_, ?_, ?_⟩
  · have h1 : (poissonTridiag n ^ m * Mα⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian]
      calc (poissonTridiag n ^ m * Mα⁻¹)ᴴ
          = (Mα⁻¹)ᴴ * (poissonTridiag n ^ m)ᴴ := Matrix.conjTranspose_mul _ _
        _ = Mα⁻¹ * poissonTridiag n ^ m := by
            rw [hMα_pd.inv.isHermitian.eq, (isHermitian_poisson_pow n m).eq]
        _ = poissonTridiag n ^ m * Mα⁻¹ := hcomm_M.symm
    have h2 : ((Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ)).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_mul (Smat n (m : ℝ)) hMα_pd.inv.isHermitian
    exact h1.sub h2
  · have hsplit : E =
        ((Smat n (m : ℝ))ᵀ * Mα⁻¹ * (Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα) * Mα⁻¹) -
        (((Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) - poissonTridiag n ^ m) * Mα⁻¹) := by
      have hunit : IsUnit Mα := hMα_pd.isUnit
      have hinv_l : Mα⁻¹ * Mα = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have hinv_r : Mα * Mα⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have hterm1 : (Smat n (m : ℝ))ᵀ * Mα⁻¹ *
          (Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα) * Mα⁻¹ =
          (Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) * Mα⁻¹ -
            (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ) := by
        calc (Smat n (m : ℝ))ᵀ * Mα⁻¹ *
              (Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα) * Mα⁻¹
            = (Smat n (m : ℝ))ᵀ * ((Mα⁻¹ * Mα) * Smat n (m : ℝ) * Mα⁻¹) -
                (Smat n (m : ℝ))ᵀ * (Mα⁻¹ * Smat n (m : ℝ) * (Mα * Mα⁻¹)) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = (Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) * Mα⁻¹ -
                (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ) := by
              rw [hinv_l, hinv_r, Matrix.one_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      dsimp [E]
      rw [hterm1]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hsplit]
    have hr_commM : (Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα).rank ≤ 2 * m := by
      have heq : Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα =
          -(α * symbolS p ^ (α - 1)) •
            (Smat n (m : ℝ) * poissonTridiag n - poissonTridiag n * Smat n (m : ℝ)) := by
        dsimp [Mα]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, neg_smul]; abel
      rw [heq]
      have hsmul : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ), (c • X).rank ≤ X.rank := fun c X ↦ by
        rw [show c • X = (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * X by simp]
        exact Matrix.rank_mul_le_right _ _
      exact (hsmul _ _).trans (rank_comm_Smat_nat_poisson n m)
    have hr1 : ((Smat n (m : ℝ))ᵀ * Mα⁻¹ *
        (Mα * Smat n (m : ℝ) - Smat n (m : ℝ) * Mα) * Mα⁻¹).rank ≤ 2 * m :=
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hr_commM)
    have hr2 : (((Smat n (m : ℝ))ᵀ * Smat n (m : ℝ) - poissonTridiag n ^ m) * Mα⁻¹).rank ≤
        2 * m ^ 2 + m :=
      (Matrix.rank_mul_le_left _ _).trans (rank_Smat_nat_transpose_mul_self_sub_poisson_pow n m)
    exact (rank_sub_le_add _ _).trans (by omega)
  · have hsub : poissonTridiag n ^ m * Mα⁻¹ - E = (Smat n (m : ℝ))ᵀ * Mα⁻¹ * Smat n (m : ℝ) := by
      dsimp [E]; abel
    rwa [hsub]

end Papers.arxiv_2609_06727

end

end
