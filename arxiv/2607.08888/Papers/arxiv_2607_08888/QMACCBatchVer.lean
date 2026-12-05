module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.QMACCPatternMatrix

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 5.2: QMA Communication Complexity Tradeoffs and Batch Verification Bounds

This module formalizes **Lemma 5.5** (`l:pm-spectral-norm`), **Theorem 5.6**
(`t:qma-cc-tradeoff-c-large`), and **Theorem 5.7** (unlabeled Theorem at
`qma-cc-batch-ver.tex:145-163`) of `arXiv:2607.08888`.
-/

public section

open scoped BigOperators
open Finset Matrix Cslib Cslib.BitString PaperLib.QueryComplexity PaperLib.CommunicationComplexity

namespace Papers.arxiv_2607_08888

/-! ### Section 5.2: Pattern Matrix Spectral Norm Recall and Theorems 5.6–5.7 -/

/-- Recall of **Lemma 5.5** (`l:pm-spectral-norm`, `qma-cc-batch-ver.tex:67-72`):
Sherstov's exact spectral-norm identity for `patternMatrix ψ`. -/
theorem pattern_matrix_spectral_norm {n k : ℕ} (hk : 1 ≤ k) (ψ : BitString n → ℝ) :
    spectralNorm (patternMatrix (k := k) ψ) =
      Real.sqrt ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        (Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin n) =>
          |fourierCoeff ψ S| * (k : ℝ) ^ (-(#S : ℝ) / 2)) :=
  spectralNorm_patternMatrix hk ψ

/-- Helper: given a relaxed `(M, ε, d')`-SBQP dual `Φ` for `h : BitString N → Bool` with `‖Φ‖₁ = 1`
and `k ≥ 2`, construct the normalized pattern matrix `Ψ = (2^{Nk} k^N)⁻¹ • PM_k(Φ)` and verify
`‖Ψ‖₁ = 1`, `α > ε`, `β ≤ ε / M`, and `Q ≥ (d' / 2) * log₂ k - log₂(1 / ε)`. -/
private lemma patternMatrix_of_relaxedSBQPDual {N k d' : ℕ} (hk : 2 ≤ k)
    {M ε : ℝ} (hε : 0 < ε) {h : BooleanFunction N} {Φ : BitString N → ℝ}
    (hΦ1 : l1Norm Φ = 1) (hdual : RelaxedSBQPDual M ε d' h Φ) :
    let F : (Fin N → BitString k) × (Fin N → Fin k × Bool) → Bool :=
      fun xy => h (fun i => indexGadget k (xy.1 i) (xy.2 i))
    let Ψ : Matrix (Fin N → BitString k) (Fin N → Fin k × Bool) ℝ :=
      ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ • patternMatrix (k := k) Φ
    matrixL1Norm Ψ = 1 ∧
    ε < (∑ p with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) ∧
    (∑ p with F p = true ∧ 0 < Ψ p.1 p.2, |Ψ p.1 p.2|) ≤ ε / M ∧
    0 < spectralNorm Ψ ∧
    ((d' : ℝ) / 2) * Real.logb 2 (k : ℝ) - Real.logb 2 (1 / ε) ≤
      Real.logb 2 ((∑ p with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) /
        (spectralNorm Ψ *
          Real.sqrt (Fintype.card (Fin N → BitString k) * Fintype.card (Fin N →
            Fin k × Bool)))) := by
  classical
  intro F Ψ
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hscale_pos : (0 : ℝ) < (2 : ℝ) ^ (N * k) * (k : ℝ) ^ N := by positivity
  -- Fiber-counting identity for any predicate on `BitString N`!
  have hfiber_sum : ∀ P : BitString N → Prop,
      (∑ p : (Fin N → BitString k) × (Fin N → Fin k × Bool) with
          P (fun i => indexGadget k (p.1 i) (p.2 i)), |Ψ p.1 p.2|) =
      ∑ z : BitString N with P z, |Φ z| := by
    intro P
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : (Fin N → BitString k) × (Fin N → Fin k × Bool) =>
        fun i => indexGadget k (p.1 i) (p.2 i)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : (Fin N → BitString k) × (Fin N →
      Fin k × Bool) =>
        (fun i => indexGadget k (p.1 i) (p.2 i)) = z),
        (if P (fun i => indexGadget k (p.1 i) (p.2 i)) then |Ψ p.1 p.2| else 0) =
        (if P z then ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ * |Φ z| else 0) := by
      intro p hp
      have hz := (Finset.mem_filter.mp hp).2
      rw [hz]; simp only [Ψ, Matrix.smul_apply, smul_eq_mul, patternMatrix_apply, hz, abs_mul,
        abs_of_pos (inv_pos.mpr hscale_pos)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_indexGadget_fiber z, nsmul_eq_mul]
    split_ifs
    · push_cast; field_simp [hscale_pos.ne']
    · simp
  have hΨ_l1 : matrixL1Norm Ψ = 1 := by
    have h1 : matrixL1Norm Ψ = ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
        matrixL1Norm (patternMatrix (k := k) Φ) := by
      simp only [Ψ, matrixL1Norm_smul, abs_of_pos (inv_pos.mpr hscale_pos)]
    rw [h1, patternMatrix_l1Norm Φ]
    have hΦ_sum : ∑ z : BitString N, |Φ z| = 1 := l1Norm_eq_sum Φ ▸ hΦ1
    rw [hΦ_sum, mul_one, inv_mul_cancel₀ hscale_pos.ne']
  have hα_eq : (∑ p with F p = true ∧ Ψ p.1 p.2 ≤ 0, |Ψ p.1 p.2|) =
      ∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z| := by
    have hfilt : (Finset.univ.filter fun p : (Fin N → BitString k) × (Fin N → Fin k × Bool) =>
          F p = true ∧ Ψ p.1 p.2 ≤ 0) =
        Finset.univ.filter fun p =>
          h (fun i => indexGadget k (p.1 i) (p.2 i)) = true ∧
          Φ (fun i => indexGadget k (p.1 i) (p.2 i)) ≤ 0 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Ψ, Matrix.smul_apply,
        smul_eq_mul, patternMatrix_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, nonpos_of_mul_nonpos_right h2 (inv_pos.mpr hscale_pos)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1,
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hscale_pos.le) h2⟩
    rw [hfilt]
    convert hfiber_sum (fun z => h z = true ∧ Φ z ≤ 0)
  have hβ_eq : (∑ p with F p = true ∧ 0 < Ψ p.1 p.2, |Ψ p.1 p.2|) =
      ∑ z : BitString N with h z = true ∧ 0 < Φ z, |Φ z| := by
    have hfilt : (Finset.univ.filter fun p : (Fin N → BitString k) × (Fin N → Fin k × Bool) =>
          F p = true ∧ 0 < Ψ p.1 p.2) =
        Finset.univ.filter fun p =>
          h (fun i => indexGadget k (p.1 i) (p.2 i)) = true ∧
          0 < Φ (fun i => indexGadget k (p.1 i) (p.2 i)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Ψ, Matrix.smul_apply,
        smul_eq_mul, patternMatrix_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, pos_of_mul_pos_right h2 (inv_nonneg.mpr hscale_pos.le)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, mul_pos (inv_pos.mpr hscale_pos) h2⟩
    rw [hfilt]
    convert hfiber_sum (fun z => h z = true ∧ 0 < Φ z)
  -- Show `α = (⟨Φ, h⟩ + 2 β) / 2`? Wait: check signs!
  -- `⟨signFun h, Φ⟩ = ∑_{h=true, Φ≤0} (-Φ) + ∑_{h=true, Φ>0} (-Φ) + ∑_{h=false, Φ≤0} Φ +
  -- ∑_{h=false, Φ>0} Φ`
  -- `= α - β - A⁻ + A⁺`, and `0 = ∑ Φ = -α + β - A⁻ + A⁺`!
  -- Subtracting: `⟨signFun h, Φ⟩ = 2 α - 2 β`, so `α = ⟨signFun h, Φ⟩ / 2 + β > ε + β ≥ ε`!!
  have hα_gt : ε < ∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z| := by
    have hbal : ∑ z : BitString N, Φ z = 0 := pureHighDegree_sum_eq_zero hdual.phd
    have hsub : innerSum (signFun h) Φ - ∑ z : BitString N, Φ z =
        2 * (∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z|) -
        2 * (∑ z : BitString N with h z = true ∧ 0 < Φ z, |Φ z|) := by
      simp only [innerSum_eq_sum, ← Finset.sum_sub_distrib]
      have hpt : ∀ z : BitString N, signFun h z * Φ z - Φ z =
          2 * (if h z = true ∧ Φ z ≤ 0 then |Φ z| else 0) -
          2 * (if h z = true ∧ 0 < Φ z then |Φ z| else 0) := by
        intro z
        cases hhz : h z <;> simp only [signFun_eq_signVal, hhz, signVal_false, signVal_true,
          one_mul, neg_one_mul]
        · simp
        · by_cases hφ : Φ z ≤ 0
          · simp [hφ, show ¬ (0 < Φ z) by linarith, abs_of_nonpos hφ]; ring
          · push Not at hφ; simp [show ¬ (Φ z ≤ 0) by linarith, hφ, abs_of_pos hφ]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    have hβ_nn : 0 ≤ ∑ z : BitString N with h z = true ∧ 0 < Φ z, |Φ z| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hdual.corr_gt]
  have hβ_le : (∑ z : BitString N with h z = true ∧ 0 < Φ z, |Φ z|) ≤ ε / M := by
    have heq : (∑ z : BitString N with h z = true ∧ 0 < Φ z, |Φ z|) =
        ∑ z : BitString N with h z = true ∧ 0 < Φ z, Φ z :=
      Finset.sum_congr rfl fun z hz => abs_of_pos (Finset.mem_filter.mp hz).2.2
    rw [heq]; exact hdual.oneSidedErr
  -- Bound `spectralNorm Ψ ≤ (√(|X||Y|))⁻¹ * k^{-d'/2}`!
  have hcard_eq : (Fintype.card (Fin N → BitString k) : ℝ) *
      (Fintype.card (Fin N → Fin k × Bool) : ℝ) = (2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← pow_mul, mul_comm k N]
    ring
  have hspec_pos : 0 < spectralNorm Ψ := by
    by_contra h0
    have hz : spectralNorm Ψ = 0 := le_antisymm (not_lt.mp h0) (spectralNorm_nonneg Ψ)
    have hnorm0 : ∀ x y, Ψ x y = 0 := by
      intro x y
      have hop := spectralNorm_mulVec_le Ψ (EuclideanSpace.single y 1)
      have hle : ‖Matrix.toEuclideanLin Ψ (EuclideanSpace.single y 1)‖ ≤ 0 := by
        simpa [hz] using hop
      have hv0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hc := congrArg (fun v : EuclideanSpace ℝ _ => v.ofLp x) hv0
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hc
    have h0_l1 : matrixL1Norm Ψ = 0 := by
      simp [matrixL1Norm_eq_sum, hnorm0]
    linarith
  have hspec_le : spectralNorm Ψ * Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) ≤
      (k : ℝ) ^ (-(d' : ℝ) / 2) := by
    have hsmul : spectralNorm Ψ =
        ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ * spectralNorm (patternMatrix (k := k) Φ) := by
      rw [show Ψ = (((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹) • patternMatrix (k := k) Φ from rfl,
        spectralNorm_smul, abs_of_pos (inv_pos.mpr hscale_pos)]
    rw [hsmul, spectralNorm_patternMatrix hk1 Φ]
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin N) =>
          |fourierCoeff Φ S| * (k : ℝ) ^ (-(#S : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(N : ℝ)) * (k : ℝ) ^ (-(d' : ℝ) / 2) := by
      refine Finset.sup'_le _ _ fun S _ => ?_
      by_cases hS : #S ≤ d'
      · have h0 := (pureHighDegree_iff_fourierCoeff Φ d').mp hdual.phd S hS
        simp only [h0, abs_zero, zero_mul]; positivity
      · push Not at hS
        have hfc : |fourierCoeff Φ S| ≤ (2 : ℝ) ^ (-(N : ℝ)) := by
          rw [fourierCoeff_eq_sum, Fintype.card_fin, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N),
            Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]
          refine mul_le_of_le_one_left (by positivity) ?_
          calc |∑ x : BitString N, Φ x * chi ℝ S x|
              ≤ ∑ x : BitString N, |Φ x * chi ℝ S x| := Finset.abs_sum_le_sum_abs _ _
            _ = l1Norm Φ := by simp [l1Norm_eq_sum, abs_mul]
            _ = 1 := hΦ1
        have hkpow : (k : ℝ) ^ (-(#S : ℝ) / 2) ≤ (k : ℝ) ^ (-(d' : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) ?_
          have : (d' : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (le_of_lt hS)
          linarith
        exact mul_le_mul hfc hkpow (by positivity) (by positivity)
    have hmul_cancel : ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
          Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) *
          (2 : ℝ) ^ (-(N : ℝ)) *
          Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) = 1 := by
      have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤
        (2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N by positivity)
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_pow]
      calc ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
              Real.sqrt ((2 : ℝ) ^ (N * k) * ((2 : ℝ) ^ N * (k : ℝ) ^ N)) * ((2 : ℝ) ^ N)⁻¹ *
              Real.sqrt ((2 : ℝ) ^ (N * k) * ((2 : ℝ) ^ N * (k : ℝ) ^ N))
          = ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ *
              (Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) *
               Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N)) := by
            rw [mul_pow]; ring
        _ = ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N)⁻¹ *
              ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) := by rw [hsq]
        _ = 1 := by rw [mul_pow]; field_simp
    calc ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
          (Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) *
            (Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin N) =>
              |fourierCoeff Φ S| * (k : ℝ) ^ (-(#S : ℝ) / 2))) *
          Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N)
        ≤ ((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
          (Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) *
            ((2 : ℝ) ^ (-(N : ℝ)) * (k : ℝ) ^ (-(d' : ℝ) / 2))) *
          Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg _)) (by positivity))
            (Real.sqrt_nonneg _)
      _ = (((2 : ℝ) ^ (N * k) * (k : ℝ) ^ N)⁻¹ *
            Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) *
            (2 : ℝ) ^ (-(N : ℝ)) *
            Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N)) * (k : ℝ) ^ (-(d' : ℝ) / 2) := by
              ring
      _ = (k : ℝ) ^ (-(d' : ℝ) / 2) := by rw [hmul_cancel, one_mul]
  refine ⟨hΨ_l1, hα_eq ▸ hα_gt, hβ_eq ▸ hβ_le, hspec_pos, ?_⟩
  rw [hα_eq, hcard_eq]
  have hα_pos : 0 < ∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z| := lt_trans hε hα_gt
  have hden_pos : 0 < spectralNorm Ψ * Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N) :=
    mul_pos hspec_pos (Real.sqrt_pos.mpr (by positivity))
  have hratio_ge : ε * (k : ℝ) ^ ((d' : ℝ) / 2) ≤
      (∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z|) /
        (spectralNorm Ψ * Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N)) := by
    rw [le_div_iff₀ hden_pos]
    calc ε * (k : ℝ) ^ ((d' : ℝ) / 2) *
          (spectralNorm Ψ * Real.sqrt ((2 : ℝ) ^ (N * k) * (2 * (k : ℝ)) ^ N))
        ≤ ε * (k : ℝ) ^ ((d' : ℝ) / 2) * (k : ℝ) ^ (-(d' : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hspec_le (by positivity)
      _ = ε * ((k : ℝ) ^ ((d' : ℝ) / 2) * (k : ℝ) ^ (-(d' : ℝ) / 2)) := by ring
      _ = ε := by
        rw [← Real.rpow_add hk_pos, show (d' : ℝ) / 2 + -(d' : ℝ) / 2 = 0 by ring,
          Real.rpow_zero, mul_one]
      _ ≤ ∑ z : BitString N with h z = true ∧ Φ z ≤ 0, |Φ z| := hα_gt.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio_ge
  rw [Real.logb_mul hε.ne' (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hk_pos,
    show Real.logb 2 ε = -Real.logb 2 (1 / ε) by
      rw [one_div, Real.logb_inv, neg_neg]] at hlog
  linarith

/-- Helper: when `1 ≤ d < signApproxDegree ε f` (with `ε < 1`) and `1 ≤ m`, `1 ≤ k`, the
gadget-composed function `(AND_m ∘ f^m) ∘ g_k^{m*n}` depends on Alice's input. -/
private lemma gadget_and_depends_on_fst {m n k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 ≤ ε) {f : BooleanFunction n}
    (hf : d < signApproxDegree ε f) :
    ∃ (x₁ x₂ : Fin (m * n) → BitString k) (y : Fin (m * n) → Fin k × Bool),
      blockComp (andFun m) f (fun i => indexGadget k (x₁ i) (y i)) = true ∧
      blockComp (andFun m) f (fun i => indexGadget k (x₂ i) (y i)) = false := by
  have hnonconst : (∃ z₁, f z₁ = true) ∧ (∃ z₂, f z₂ = false) := by
    constructor
    · by_contra h; push Not at h
      have h0 : signApproxDegree ε f = 0 := by
        refine Nat.le_zero.mp (signApproxDegree_le_of_mem_lowDegree
          (p := fun _ => (1 : ℝ)) (const_mem_lowDegree 0 1) fun z => ?_)
        have hf0 : f z = false := Bool.eq_false_iff.mpr (h z)
        simp [hf0, hε0]
      omega
    · by_contra h; push Not at h
      have h0 : signApproxDegree ε f = 0 := by
        refine Nat.le_zero.mp (signApproxDegree_le_of_mem_lowDegree
          (p := fun _ => (-1 : ℝ)) (const_mem_lowDegree 0 (-1)) fun z => ?_)
        have hf1 : f z = true := Bool.eq_true_of_not_eq_false (h z)
        simp [hf1, hε0]
      omega
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hnonconst
  let y : Fin (m * n) → Fin k × Bool := fun _ => (⟨0, hk⟩, false)
  let x₁ : Fin (m * n) → BitString k := fun p _ => z₁ (finProdFinEquiv.symm p).2
  let x₂ : Fin (m * n) → BitString k := fun p _ => z₂ (finProdFinEquiv.symm p).2
  refine ⟨x₁, x₂, y, ?_, ?_⟩
  · simp only [blockComp_apply, andFun_apply, decide_eq_true_eq]
    have hall : ∀ i : Fin m, f (fun j => indexGadget k (x₁ (finProdFinEquiv (i,
      j))) (y (finProdFinEquiv (i, j)))) = true := by
      intro i; convert hz₁ using 2; ext j
      simp only [x₁, y, indexGadget_apply, Bool.xor_false, Equiv.symm_apply_apply]
    have hfull : (Finset.univ.filter fun i : Fin m =>
        f (fun j => indexGadget k (x₁ (finProdFinEquiv (i, j))) (y (finProdFinEquiv (i, j)))) =
          true) = Finset.univ := by
      ext i; simp [hall i]
    rw [weight, hfull, Finset.card_univ, Fintype.card_fin]
  · simp only [blockComp_apply, andFun_apply, decide_eq_false_iff_not, not_le]
    have hall : ∀ i : Fin m, f (fun j => indexGadget k (x₂ (finProdFinEquiv (i,
      j))) (y (finProdFinEquiv (i, j)))) = false := by
      intro i; convert hz₂ using 2; ext j
      simp only [x₂, y, indexGadget_apply, Bool.xor_false, Equiv.symm_apply_apply]
    have h0 : weight (fun i : Fin m =>
        f (fun j => indexGadget k (x₂ (finProdFinEquiv (i, j))) (y (finProdFinEquiv (i, j))))) =
          0 :=
      Finset.card_eq_zero.mpr (by ext i; simp [hall i])
    omega

/-- **Theorem 5.6** (`t:qma-cc-tradeoff-c-large`, `qma-cc-batch-ver.tex:74-143`):
for every `k ≥ 2` and `C_w > 0`, there exist `c_cc > 0` and `m₀ : ℕ` such that for all `m ≥ m₀`,
`n`, `d ≥ 1`, `f : BitString n → Bool` with `signApproxDegree (1 - 1/m) f > d`, every
`QuantumCommProtocol` computing `(AND_m ∘ f^m) ∘ g_k^{m*n}` with witness length `w ≤ C_w * m`
has communication cost `P.comm ≥ c_cc * d * √(m / max(w, 1))`. -/
theorem qma_cc_tradeoff_c_large {k : ℕ} (hk : 2 ≤ k) {C_w : ℝ} (hCw : 0 < C_w) :
    ∃ (c_cc : ℝ) (m₀ : ℕ), 0 < c_cc ∧
      ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → (w : ℝ) ≤ C_w * (m : ℝ) →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 - 1 / (m : ℝ)) f →
          ∀ P : QuantumCommProtocol (Fin (m * n) → BitString k) (Fin (m * n) → Fin k × Bool) w,
            P.Computes (fun xy => blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i)))
              (1 / 3) (1 / 3) →
            c_cc * (d : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤ (P.comm : ℝ) := by
  obtain ⟨τ, c_deg, m₁, hτ, hc_deg, hdual⟩ := large_error_to_sbqp_dual (c := 1) (C₁ :=
    1) one_pos one_pos
  let Mlog : ℕ := ⌈(2 : ℝ) ^ (4 * (C_w + 4) / τ)⌉₊ + 1
  let c_cc : ℝ := min (c_deg / (12 * (C_w + 4))) (c_deg / (76800 * Real.sqrt (C_w + 4)))
  refine ⟨c_cc, max m₁ (max Mlog 16), lt_min (by positivity) (by positivity), ?_⟩
  intro m n d w hm hd hw f hf P hP
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmM : Mlog ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm16 : 16 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let w_eff : ℕ := max w 4
  let ε : ℝ := max ((2 : ℝ) ^ (-(w_eff : ℤ))) ((2 : ℝ) ^ (-((m : ℤ) + 2)))
  have hε_lo : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ε := le_max_right _ _
  have hε_hi : ε ≤ 1 / 12 := by
    refine max_le ?_ ?_
    · calc (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
    · calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hf' : d < signApproxDegree (1 - (m : ℝ) ^ (-1 : ℝ)) f := by
    rwa [Real.rpow_neg_one, ← one_div]
  obtain ⟨d', Φ, hd'_ge, hΦ1, hΦ_dual⟩ :=
    hdual hm1 hd hε_lo hε_hi (fun h => absurd h (not_lt.mpr le_rfl)) hf'
  set M : ℝ := ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ))
  have hM_pos : 0 < M := by positivity
  obtain ⟨hΨ1, hα_gt, hβ_le, hspec_pos, hQ_ge⟩ :=
    patternMatrix_of_relaxedSBQPDual hk hε_pos hΦ1 hΦ_dual
  have hlog_ε : Real.logb 2 (1 / ε) = min (w_eff : ℝ) ((m : ℝ) + 2) := by
    simp only [ε]
    by_cases hwm : w_eff ≤ m + 2
    · have hge : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(w_eff : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [max_eq_left hge, min_eq_left (by exact_mod_cast hwm : (w_eff : ℝ) ≤ (m : ℝ) + 2),
        one_div, _root_.zpow_neg, inv_inv, ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num), Int.cast_natCast]
    · have hge : (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [max_eq_right hge, min_eq_right (by exact_mod_cast (by omega : m + 2 ≤ w_eff) :
        (m : ℝ) + 2 ≤ (w_eff : ℝ)), one_div, _root_.zpow_neg, inv_inv, ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  have hweff_le : (w_eff : ℝ) ≤ (C_w + 4) * (m : ℝ) := by
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hmax : max (w : ℝ) 4 ≤ (C_w + 4) * (m : ℝ) := max_le (by nlinarith) (by nlinarith)
    simpa [w_eff, Nat.cast_max] using hmax
  have hlog_ge : (w_eff : ℝ) / (C_w + 4) ≤ Real.logb 2 (1 / ε) := by
    rw [hlog_ε]; refine le_min ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ C_w + 4 := by linarith
      nlinarith [show (0 : ℝ) ≤ w_eff by positivity]
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_le : Real.logb 2 (1 / ε) ≤ (w_eff : ℝ) := by rw [hlog_ε]; exact min_le_left _ _
  have hlogk : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hweff_pos : (0 : ℝ) < w_eff := by exact_mod_cast (show 0 < w_eff by omega)
  have hweff_4 : (w_eff : ℝ) ≤ 4 * max (w : ℝ) 1 := by
    have : max (w : ℝ) 4 ≤ 4 * max (w : ℝ) 1 :=
      max_le (by linarith [le_max_left (w : ℝ) 1, le_max_right (w : ℝ) 1])
        (by linarith [le_max_right (w : ℝ) 1])
    simpa [w_eff, Nat.cast_max] using this
  have hsqrt_weff : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
      Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := by
    have hdiv : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) ≤ (m : ℝ) / (w_eff : ℝ) := by
      have hdiv_eq : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) =
          (m : ℝ) / (4 * max (w : ℝ) 1) := by ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_left hm_pos.le hweff_pos hweff_4
    calc (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1)
        = Real.sqrt ((1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := Real.sqrt_le_sqrt hdiv
  have hcomm1 : 1 ≤ P.comm :=
    comm_pos_of_depends_on_fst P hP (gadget_and_depends_on_fst (by omega) (by omega) hd
      (by rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast (by omega : 1 ≤ m)) hf)
  set Q : ℝ := Real.logb 2
    ((∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
        blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
        (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
      |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2|) /
      (spectralNorm (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) *
        Real.sqrt (Fintype.card (Fin (m * n) → BitString k) * Fintype.card (Fin (m * n) →
          Fin k × Bool))))
  have hQ_lo : (d' : ℝ) / 2 - (w_eff : ℝ) ≤ Q := by
    have h1 : (d' : ℝ) / 2 ≤ ((d' : ℝ) / 2) * Real.logb 2 (k : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogk
    linarith
  by_cases hQ_big : 2 * ((w : ℝ) + 2) ≤ Q
  · -- Apply `pattern_matrix_method`!
    have hlogm : 4 * (C_w + 4) / τ ≤ Real.logb 2 (m : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 * (C_w + 4) / τ) ≤ (m : ℝ) := by
        have hc := Nat.le_ceil ((2 : ℝ) ^ (4 * (C_w + 4) / τ))
        have h2 : (⌈(2 : ℝ) ^ (4 * (C_w + 4) / τ)⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    have hw_cond : (∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
            blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
            0 < (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2,
          |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2|) *
          (2 : ℝ) ^ (w + 2) ≤
        ∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
            blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
            (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
          |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2| := by
      have h2wM : (2 : ℝ) ^ (w + 2) ≤ M := by
        have hexp : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤
            τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) := by
          have hsqrt_ge : (w_eff : ℝ) / (C_w + 4) ≤ Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
            have hsq : ((w_eff : ℝ) / (C_w + 4)) ^ 2 ≤ (m : ℝ) * Real.logb 2 (1 / ε) := by
              rw [sq]
              exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith))
                hlog_ge (by positivity) hm_pos.le
            exact (Real.sqrt_sq (show 0 ≤ (w_eff : ℝ) / (C_w + 4) by positivity)).symm.trans_le
              (Real.sqrt_le_sqrt hsq)
          have h3 : (4 : ℝ) * (w_eff : ℝ) ≤
            τ * ((w_eff : ℝ) / (C_w + 4)) * Real.logb 2 (m : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlogm (show 0 ≤
              τ * ((w_eff : ℝ) / (C_w + 4)) by positivity)
            have hc : τ * ((w_eff : ℝ) / (C_w + 4)) * (4 * (C_w + 4) / τ) = 4 * (w_eff : ℝ) := by
              field_simp [hτ.ne', (show C_w + 4 ≠ 0 by linarith)]
            linarith
          have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le)
            (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
              (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)))
          have hw_le : (w : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_left w 4)
          have h4_le : (4 : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_right w 4)
          linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show (2 : ℝ) ^ ((w : ℝ) + 2) = (2 : ℝ) ^ (w + 2) by
            rw [← Real.rpow_natCast]; push_cast; rfl] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow hε_pos.le
        rw [mul_left_comm, mul_one_div_cancel hε_pos.ne', mul_one] at hmul
        exact hmul
      have h1 : (ε / M) * (2 : ℝ) ^ (w + 2) ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; exact mul_le_mul_of_nonneg_left h2wM hε_pos.le
      exact (mul_le_mul_of_nonneg_right hβ_le (by positivity)).trans (h1.trans hα_gt.le)
    have hpm := pattern_matrix_method _ _ hΨ1 P hP (lt_trans hε_pos hα_gt) hspec_pos hw_cond hQ_big
    -- Note `Q ≥ 2 (w + 2) ≥ 2 * w_eff` (since `w_eff = max w 4` and `2*(w+2) ≥ w_eff`!),
    -- wait: `Q ≥ 2 * (w + 2)` gives `Q ≥ w_eff`! Wait: if `w < 4`, `2*(w+2) ≥ 4 = w_eff`!
    -- If `w ≥ 4`, `2*(w+2) ≥ w = w_eff`! So `w_eff ≤ Q` ALWAYS!
    -- Therefore `(d' / 2) - w_eff ≤ Q` gives `d' / 2 ≤ 2 * Q`, i.e., `Q ≥ d' / 4`!
    have hweff_le_Q : (w_eff : ℝ) ≤ Q := by
      have hw_r : (w : ℝ) ≤ Q / 2 - 2 := by linarith
      have h4_r : (4 : ℝ) ≤ Q := by linarith
      have : max (w : ℝ) 4 ≤ Q := max_le (by linarith) h4_r
      simpa [w_eff, Nat.cast_max] using this
    have hQ_ge_d : (d' : ℝ) / 4 ≤ Q := by linarith
    -- Also `max (w : ℝ) 1 ≤ w_eff` and `max (log₂(1/α)) 1 ≤ w_eff` (since `α > ε` gives `log₂(1/α)
    -- ≤ log₂(1/ε) ≤ w_eff`!)
    have hlogα_le : max (Real.logb 2 (1 / (∑ p with (fun xy : (Fin (m * n) →
      BitString k) × (Fin (m * n) → Fin k × Bool) =>
        blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
        (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
      |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k :=
        k) Φ) p.1 p.2|))) 1 ≤ (w_eff : ℝ) := by
      refine max_le ?_ (by exact_mod_cast (show 1 ≤ w_eff by omega))
      have hinv : 1 / (∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) →
        Fin k × Bool) =>
          blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
          (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
        |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k :=
          k) Φ) p.1 p.2|) ≤ 1 / ε :=
        div_le_div_of_nonneg_left zero_le_one hε_pos hα_gt.le
      exact (Real.logb_le_logb_of_le (by norm_num)
        (div_pos zero_lt_one (lt_trans hε_pos hα_gt)) hinv).trans hlog_le
    have hw_le_eff : max (w : ℝ) 1 ≤ (w_eff : ℝ) :=
      max_le (by exact_mod_cast (le_max_left w 4)) (by exact_mod_cast (show 1 ≤ w_eff by omega))
    have hmin_ge : Q / (w_eff : ℝ) ≤ min (Q / max (w : ℝ) 1) (Q / max (Real.logb 2 (1 / _)) 1) :=
      le_min (div_le_div_of_nonneg_left (by linarith) (by positivity) hw_le_eff)
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hlogα_le)
    have hsqrt_div : Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w + 4) * (w_eff : ℝ) =
        Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) := by
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le, Real.sqrt_div hweff_pos.le]
      field_simp [(Real.sqrt_pos.mpr hweff_pos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < C_w +
        4)).ne']
      exact (Real.sq_sqrt hweff_pos.le).symm
    have hQ_div_ge : (c_deg / (4 * Real.sqrt (C_w +
      4))) * (d : ℝ) * Real.sqrt ((m : ℝ) / (w_eff : ℝ)) ≤
        Q / (w_eff : ℝ) := by
      rw [le_div_iff₀ hweff_pos]
      have hsqrt_lo : Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) ≤
          Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_ge hm_pos.le)
      have h1 : (c_deg / 4) * (d : ℝ) * Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) ≤ Q := by
        have := (mul_le_mul_of_nonneg_left hsqrt_lo (by positivity)).trans hd'_ge
        linarith
      rw [← hsqrt_div] at h1
      have hrew : (c_deg / (4 * Real.sqrt (C_w +
        4))) * (d : ℝ) * Real.sqrt ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ) =
          (c_deg / 4) * (d : ℝ) * (Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w +
            4) * (w_eff : ℝ)) := by ring
      rw [hrew]; exact h1
    have hcomm_ge : (c_deg / (76800 * Real.sqrt (C_w +
      4))) * (d : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
        (P.comm : ℝ) := by
      have h1 : (1 / 9600 : ℝ) * (Q / (w_eff : ℝ)) ≤ (P.comm : ℝ) :=
        (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)).trans hpm
      have h2 := (mul_le_mul_of_nonneg_left hQ_div_ge (by norm_num : (0 : ℝ) ≤ 1 / 9600)).trans h1
      have h3 := mul_le_mul_of_nonneg_left hsqrt_weff
        (show 0 ≤ c_deg / (38400 * Real.sqrt (C_w + 4)) * (d : ℝ) by positivity)
      have hrew1 : c_deg / (76800 * Real.sqrt (C_w + 4)) * (d : ℝ) *
          Real.sqrt ((m : ℝ) / max (w : ℝ) 1) =
          c_deg / (38400 * Real.sqrt (C_w + 4)) * (d : ℝ) *
            ((1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) := by ring
      have hrew2 : c_deg / (38400 * Real.sqrt (C_w + 4)) * (d : ℝ) *
          Real.sqrt ((m : ℝ) / (w_eff : ℝ)) =
          (1 / 9600 : ℝ) * (c_deg / (4 * Real.sqrt (C_w + 4)) * (d : ℝ) *
            Real.sqrt ((m : ℝ) / (w_eff : ℝ))) := by ring
      rw [hrew1]; rw [← hrew2] at h2; exact h3.trans h2
    have hc_le : c_cc ≤ c_deg / (76800 * Real.sqrt (C_w + 4)) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg d))
      (Real.sqrt_nonneg _)).trans hcomm_ge
  · -- Small-`Q` case (`Q < 2 * (w + 2)`): `d * √(m / w_eff)` is bounded, and `P.comm ≥ 1`.
    push Not at hQ_big
    have h2w_le : 2 * ((w : ℝ) + 2) ≤ 3 * (w_eff : ℝ) := by
      have hw_le : (w : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_left w 4)
      have h4_le : (4 : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_right w 4)
      linarith
    have hd'_le : (d' : ℝ) ≤ 8 * (w_eff : ℝ) := by linarith
    have hsqrt_lo : Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) ≤
        Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_ge hm_pos.le)
    have hprod_le : c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) ≤
      8 * (w_eff : ℝ) :=
      ((mul_le_mul_of_nonneg_left hsqrt_lo (by positivity)).trans hd'_ge).trans hd'_le
    have hsqrt_div : Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w + 4) * (w_eff : ℝ) =
        Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) := by
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le, Real.sqrt_div hweff_pos.le]
      field_simp [(Real.sqrt_pos.mpr hweff_pos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < C_w +
        4)).ne']
      exact (Real.sq_sqrt hweff_pos.le).symm
    rw [← hsqrt_div] at hprod_le
    have hdiv_w := le_of_mul_le_mul_right
      (show c_deg * (d : ℝ) * (Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w +
        4)) * (w_eff : ℝ) ≤
          8 * (w_eff : ℝ) by linarith) hweff_pos
    have hc_le : c_cc ≤ c_deg / (12 * (C_w + 4)) := min_le_left _ _
    have hcomm_r : (1 : ℝ) ≤ (P.comm : ℝ) := by exact_mod_cast hcomm1
    have hsqrt_half : Real.sqrt (C_w + 4) ≤ (C_w + 4) / 2 := by
      have hsq : C_w + 4 ≤ ((C_w + 4) / 2) ^ 2 := by nlinarith only [hCw]
      rw [← Real.sqrt_sq (show 0 ≤ (C_w + 4) / 2 by linarith)]
      exact Real.sqrt_le_sqrt hsq
    have hbound12 : c_deg / (12 * (C_w + 4)) * (d : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
      1 := by
      have h1 : c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) / (w_eff : ℝ)) ≤ 8 * Real.sqrt (C_w + 4) := by
        rw [← mul_div_assoc] at hdiv_w
        exact (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < C_w + 4))).mp hdiv_w
      have h2 := mul_le_mul_of_nonneg_left hsqrt_weff (show 0 ≤ c_deg * (d : ℝ) by positivity)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg d))
      (Real.sqrt_nonneg _)).trans hbound12).trans hcomm_r

/-- **Theorem 5.7** (unlabeled Theorem at `qma-cc-batch-ver.tex:145-163`):
1. For every `k ≥ 2`, `c > 0`, `C_w > 0`, there exist `c_cc > 0` and `m₀` such that for `m ≥ m₀`,
   `d ≥ 1`, `signApproxDegree (1 - m^{-c}) f > d`, every `QMA^cc` protocol for
   `(AND_m ∘ f^m) ∘ g_k^{m*n}` with `w ≤ C_w * m` has `P.comm ≥ c_cc * d`.
2. For every `k ≥ 2`, there exist `c_cc > 0` and `m₀` such that for all `m ≥ m₀`, `d ≥ 1`,
   `signApproxDegree (1/3) f > d`, every `QMA^cc` protocol for `(AND_m ∘ f^m) ∘ g_k^{m*n}` with
   `w ≤ m - 4` has `P.comm ≥ c_cc * d`. -/
theorem qma_cc_lb_small_error {k : ℕ} (hk : 2 ≤ k) :
    (∀ {c C_w : ℝ}, 0 < c → 0 < C_w →
      ∃ (c_cc : ℝ) (m₀ : ℕ), 0 < c_cc ∧
        ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → (w : ℝ) ≤ C_w * (m : ℝ) →
          ∀ {f : BooleanFunction n},
            d < signApproxDegree (1 - (m : ℝ) ^ (-c)) f →
            ∀ P : QuantumCommProtocol (Fin (m * n) → BitString k) (Fin (m * n) → Fin k × Bool) w,
              P.Computes
                (fun xy => blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i)))
                (1 / 3) (1 / 3) →
              c_cc * (d : ℝ) ≤ (P.comm : ℝ)) ∧
    (∃ (c_cc : ℝ) (m₀ : ℕ), 0 < c_cc ∧
      ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → w ≤ m - 4 →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 / 3) f →
          ∀ P : QuantumCommProtocol (Fin (m * n) → BitString k) (Fin (m * n) → Fin k × Bool) w,
            P.Computes (fun xy => blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i)))
              (1 / 3) (1 / 3) →
            c_cc * (d : ℝ) ≤ (P.comm : ℝ)) := by
  have hlogk : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  constructor
  · -- Part 1
    intro c C_w hc hCw
    obtain ⟨τ, c_deg, m₁, hτ, hc_deg, hdual⟩ := large_error_to_sbqp_dual (c := c) (C₁ :=
      1) hc one_pos
    let Mlog : ℕ := ⌈(2 : ℝ) ^ ((C_w + 4) / τ)⌉₊ + 1
    refine ⟨min (c_deg / (6 * (C_w + 2))) (c_deg / (38400 * (C_w + 2))),
      max m₁ (max Mlog 16), lt_min (by positivity) (by positivity), ?_⟩
    intro m n d w hm hd hw f hf P hP
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hmM : Mlog ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm16 : 16 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (2 : ℝ) ^ (-((m : ℤ) + 2))
    have hε_pos : 0 < ε := by positivity
    have hε_hi : ε ≤ 1 / 12 := by
      calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
    have hε_c1 : ε ≤ (2 : ℝ) ^ (-(1 : ℝ) * (m : ℝ)) := by
      simp only [ε, neg_one_mul]
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    obtain ⟨d', Φ, hd'_ge, hΦ1, hΦ_dual⟩ := hdual hm1 hd le_rfl hε_hi (fun _ => hε_c1) hf
    set M : ℝ := ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ))
    have hM_pos : 0 < M := by positivity
    obtain ⟨hΨ1, hα_gt, hβ_le, hspec_pos, hQ_ge⟩ :=
      patternMatrix_of_relaxedSBQPDual hk hε_pos hΦ1 hΦ_dual
    have hlog_ε : Real.logb 2 (1 / ε) = (m : ℝ) + 2 := by
      simp only [ε, one_div, _root_.zpow_neg, inv_inv]
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add,
        Int.cast_natCast, Int.cast_ofNat]
    have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
      rw [hlog_ε]
      calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
        _ ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
    have hd'_m : c_deg * (d : ℝ) * (m : ℝ) ≤ (d' : ℝ) :=
      (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)).trans hd'_ge
    have hcomm1 : 1 ≤ P.comm := by
      have hm_c1 : (m : ℝ) ^ (-c) < 1 := by
        rw [Real.rpow_neg hm_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < m)) hc)
      exact comm_pos_of_depends_on_fst P hP (gadget_and_depends_on_fst (by omega) (by omega) hd
        (by linarith) hf)
    set Q : ℝ := Real.logb 2
      ((∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
          blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
          (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
        |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2|) /
        (spectralNorm (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) *
          Real.sqrt (Fintype.card (Fin (m * n) → BitString k) * Fintype.card (Fin (m * n) →
            Fin k × Bool))))
    have hQ_lo : (d' : ℝ) / 2 - ((m : ℝ) + 2) ≤ Q := by
      have h1 : (d' : ℝ) / 2 ≤ ((d' : ℝ) / 2) * Real.logb 2 (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlogk
      rw [hlog_ε] at hQ_ge; linarith
    by_cases hQ_big : 2 * ((w : ℝ) + 2) ≤ Q
    · have hlogm : (C_w + 4) / τ ≤ Real.logb 2 (m : ℝ) := by
        have h1 : (2 : ℝ) ^ ((C_w + 4) / τ) ≤ (m : ℝ) := by
          have hc := Nat.le_ceil ((2 : ℝ) ^ ((C_w + 4) / τ))
          have h2 : (⌈(2 : ℝ) ^ ((C_w + 4) / τ)⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          linarith
        have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
      have h2wM : (2 : ℝ) ^ (w + 2) ≤ M := by
        have hexp : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤
            τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) := by
          have h1 : (C_w + 4) * (m : ℝ) ≤ τ * (m : ℝ) * Real.logb 2 (m : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlogm (show 0 ≤ τ * (m : ℝ) by positivity)
            have hc : τ * (m : ℝ) * ((C_w + 4) / τ) = (C_w + 4) * (m : ℝ) := by field_simp [hτ.ne']
            linarith
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le)
            (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
              (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)))
          have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
          have hlo : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤ (C_w + 4) * (m : ℝ) := by
            rw [hlog_ε]; nlinarith only [hw, hm16_r]
          linarith
        have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          show (2 : ℝ) ^ ((w : ℝ) + 2) = (2 : ℝ) ^ (w + 2) by
            rw [← Real.rpow_natCast]; push_cast; rfl] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow hε_pos.le
        rw [mul_left_comm, mul_one_div_cancel hε_pos.ne', mul_one] at hmul
        exact hmul
      have hw_cond : _ * (2 : ℝ) ^ (w + 2) ≤ _ :=
        (mul_le_mul_of_nonneg_right hβ_le (by positivity)).trans
          ((by rw [div_mul_eq_mul_div,
            div_le_iff₀ hM_pos]; exact mul_le_mul_of_nonneg_left h2wM hε_pos.le :
            (ε / M) * (2 : ℝ) ^ (w + 2) ≤ ε).trans hα_gt.le)
      have hpm :=
        pattern_matrix_method _ _ hΨ1 P hP (lt_trans hε_pos hα_gt) hspec_pos hw_cond hQ_big
      have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      have hmax_m : max (w : ℝ) 1 ≤ (C_w + 2) * (m : ℝ) :=
        max_le (by nlinarith only [hw, hm_pos]) (by nlinarith only [hm16_r, hCw])
      have hlogα_m : max (Real.logb 2 (1 /
          (∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
            blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
            (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2
              ≤ 0,
            |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ •
              patternMatrix (k := k) Φ) p.1 p.2|))) 1 ≤ (C_w + 2) * (m : ℝ) := by
        refine max_le ?_ (by nlinarith only [hm16_r, hCw])
        have hinv := div_le_div_of_nonneg_left zero_le_one hε_pos hα_gt.le
        have h1 := (Real.logb_le_logb_of_le (by norm_num)
          (div_pos zero_lt_one (lt_trans hε_pos hα_gt)) hinv).trans hlog_ε.le
        nlinarith only [h1, hm16_r, hCw]
      by_cases hd'_small : (d' : ℝ) ≤ 4 * ((m : ℝ) + 2)
      · have h1 : c_deg * (d : ℝ) * (m : ℝ) ≤ 6 * (m : ℝ) := by linarith
        have h2 := le_of_mul_le_mul_right h1 hm_pos
        have hcomm_r : (1 : ℝ) ≤ (P.comm : ℝ) := by exact_mod_cast hcomm1
        have hmin_le : min (c_deg / (6 * (C_w + 2))) (c_deg / (38400 * (C_w + 2))) ≤
          c_deg / (6 * (C_w + 2)) :=
          min_le_left _ _
        have h3 : (c_deg / 6) * (d : ℝ) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
        have h4 : (c_deg / (6 * (C_w + 2))) * (d : ℝ) ≤ (c_deg / 6) * (d : ℝ) := by
          have : c_deg / (6 * (C_w + 2)) ≤ c_deg / 6 :=
            div_le_div_of_nonneg_left hc_deg.le (by norm_num) (by linarith)
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)
        have := mul_le_mul_of_nonneg_right hmin_le (Nat.cast_nonneg d)
        linarith
      · push Not at hd'_small
        have hQ_d : (d' : ℝ) / 4 ≤ Q := by linarith
        have hmin_ge : Q / ((C_w + 2) * (m : ℝ)) ≤
            min (Q / max (w : ℝ) 1) (Q / max (Real.logb 2 (1 / _)) 1) :=
          le_min (div_le_div_of_nonneg_left (by linarith) (by positivity) hmax_m)
            (div_le_div_of_nonneg_left (by linarith) (by positivity) hlogα_m)
        have h1 : (c_deg / (4 * (C_w + 2))) * (d : ℝ) ≤ Q / ((C_w + 2) * (m : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hrew : (c_deg / (4 * (C_w + 2))) * (d : ℝ) * ((C_w + 2) * (m : ℝ)) =
              (c_deg * (d : ℝ) * (m : ℝ)) / 4 := by
            field_simp [(show C_w + 2 ≠ 0 by linarith)]
          rw [hrew]; linarith
        have h2 : (c_deg / (38400 * (C_w + 2))) * (d : ℝ) ≤ (P.comm : ℝ) := by
          have hle := (mul_le_mul_of_nonneg_left (h1.trans hmin_ge) (by norm_num : (0 : ℝ) ≤
            1 / 9600)).trans hpm
          have hrew : (c_deg / (38400 * (C_w + 2))) * (d : ℝ) =
              (1 / 9600 : ℝ) * ((c_deg / (4 * (C_w + 2))) * (d : ℝ)) := by
            field_simp [(show C_w + 2 ≠ 0 by linarith)]; norm_num
          rw [hrew]; exact hle
        have hmin_le := mul_le_mul_of_nonneg_right
          (min_le_right (c_deg / (6 * (C_w + 2))) (c_deg / (38400 * (C_w + 2)))) (Nat.cast_nonneg d)
        exact hmin_le.trans h2
    · push Not at hQ_big
      have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      have h1 : (d' : ℝ) ≤ 4 * (w : ℝ) + 2 * (m : ℝ) + 12 := by linarith
      have h2 : c_deg * (d : ℝ) * (m : ℝ) ≤ (4 * C_w + 4) * (m : ℝ) := by linarith
      have h3 := le_of_mul_le_mul_right h2 hm_pos
      have hcomm_r : (1 : ℝ) ≤ (P.comm : ℝ) := by exact_mod_cast hcomm1
      have h4 : (c_deg / (6 * (C_w + 2))) * (d : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have hmin_le := mul_le_mul_of_nonneg_right
        (min_le_left (c_deg / (6 * (C_w + 2))) (c_deg / (38400 * (C_w + 2)))) (Nat.cast_nonneg d)
      linarith
  · -- Part 2 (`w ≤ m - 4`)
    obtain ⟨c_deg, m₁, hc_deg, hdual⟩ := const_error_to_sbqp_dual
    refine ⟨min (c_deg / 12) (c_deg / 76800), max m₁ 16, lt_min (by positivity) (by positivity), ?_⟩
    intro m n d w hm hd hw f hf P hP
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm16 : 16 ≤ m := le_trans (le_max_right _ _) hm
    have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (2 : ℝ) ^ (-((m : ℤ) + 2))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨d', Φ, hd'_ge, hΦ1, hΦ_dual⟩ := hdual hm1 hd hf
    obtain ⟨hΨ1, hα_gt, hβ_le, hspec_pos, hQ_ge⟩ :=
      patternMatrix_of_relaxedSBQPDual hk hε_pos hΦ1 hΦ_dual
    have hlog_ε : Real.logb 2 (1 / ε) = (m : ℝ) + 2 := by
      simp only [ε, one_div, _root_.zpow_neg, inv_inv]
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add,
        Int.cast_natCast, Int.cast_ofNat]
    have hcomm1 : 1 ≤ P.comm :=
      comm_pos_of_depends_on_fst P hP (gadget_and_depends_on_fst (by omega) (by omega) hd
        (by norm_num) hf)
    set Q : ℝ := Real.logb 2
      ((∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
          blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
          (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2 ≤ 0,
        |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2|) /
        (spectralNorm (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) *
          Real.sqrt (Fintype.card (Fin (m * n) → BitString k) * Fintype.card (Fin (m * n) →
            Fin k × Bool))))
    have hQ_lo : (d' : ℝ) / 2 - ((m : ℝ) + 2) ≤ Q := by
      have h1 : (d' : ℝ) / 2 ≤ ((d' : ℝ) / 2) * Real.logb 2 (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlogk
      rw [hlog_ε] at hQ_ge; linarith
    by_cases hQ_big : 2 * ((w : ℝ) + 2) ≤ Q
    · have h2wM : (2 : ℝ) ^ (w + 2) ≤ (2 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : (ε / (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (w + 2) ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h2wM hε_pos.le
      have hw_cond :=
        (mul_le_mul_of_nonneg_right hβ_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (w + 2))).trans
          (h1.trans hα_gt.le)
      have hpm :=
        pattern_matrix_method _ _ hΨ1 P hP (lt_trans hε_pos hα_gt) hspec_pos hw_cond hQ_big
      have hmax_m : max (w : ℝ) 1 ≤ 2 * (m : ℝ) := by
        have hw_r : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : w ≤ m)
        exact max_le (by linarith) (by linarith)
      have hlogα_m : max (Real.logb 2 (1 /
          (∑ p with (fun xy : (Fin (m * n) → BitString k) × (Fin (m * n) → Fin k × Bool) =>
            blockComp (andFun m) f (fun i => indexGadget k (xy.1 i) (xy.2 i))) p = true ∧
            (((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ • patternMatrix (k := k) Φ) p.1 p.2
              ≤ 0,
            |(((2 : ℝ) ^ (m * n * k) * (k : ℝ) ^ (m * n))⁻¹ •
              patternMatrix (k := k) Φ) p.1 p.2|))) 1 ≤ 2 * (m : ℝ) := by
        refine max_le ?_ (by linarith)
        have hinv := div_le_div_of_nonneg_left zero_le_one hε_pos hα_gt.le
        have h1 := (Real.logb_le_logb_of_le (by norm_num)
          (div_pos zero_lt_one (lt_trans hε_pos hα_gt)) hinv).trans hlog_ε.le
        linarith
      by_cases hd'_small : (d' : ℝ) ≤ 4 * ((m : ℝ) + 2)
      · have h1 : c_deg * (d : ℝ) * (m : ℝ) ≤ 6 * (m : ℝ) := by linarith
        have h2 := le_of_mul_le_mul_right h1 hm_pos
        have hcomm_r : (1 : ℝ) ≤ (P.comm : ℝ) := by exact_mod_cast hcomm1
        have h3 : (c_deg / 12) * (d : ℝ) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
        have hmin_le :=
          mul_le_mul_of_nonneg_right (min_le_left (c_deg / 12) (c_deg / 76800)) (Nat.cast_nonneg d)
        linarith
      · push Not at hd'_small
        have hQ_d : (d' : ℝ) / 4 ≤ Q := by linarith
        have hmin_ge : Q / (2 * (m : ℝ)) ≤
            min (Q / max (w : ℝ) 1) (Q / max (Real.logb 2 (1 / _)) 1) :=
          le_min (div_le_div_of_nonneg_left (by linarith) (by positivity) hmax_m)
            (div_le_div_of_nonneg_left (by linarith) (by positivity) hlogα_m)
        have h1 : (c_deg / 8) * (d : ℝ) ≤ Q / (2 * (m : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hrew : (c_deg / 8) * (d : ℝ) * (2 * (m : ℝ)) = (c_deg * (d : ℝ) * (m : ℝ)) / 4 := by
            ring
          rw [hrew]; linarith
        have h2 : (c_deg / 76800) * (d : ℝ) ≤ (P.comm : ℝ) := by
          have hle := (mul_le_mul_of_nonneg_left (h1.trans hmin_ge) (by norm_num : (0 : ℝ) ≤
            1 / 9600)).trans hpm
          have hrew : (c_deg / 76800) * (d : ℝ) =
              (1 / 9600 : ℝ) * ((c_deg / 8) * (d : ℝ)) := by ring
          rw [hrew]; exact hle
        have hmin_le :=
          mul_le_mul_of_nonneg_right (min_le_right (c_deg / 12) (c_deg / 76800)) (Nat.cast_nonneg d)
        exact hmin_le.trans h2
    · push Not at hQ_big
      have hw_r : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : w ≤ m)
      have h1 : c_deg * (d : ℝ) * (m : ℝ) ≤ 12 * (m : ℝ) := by linarith
      have h2 := le_of_mul_le_mul_right h1 hm_pos
      have hcomm_r : (1 : ℝ) ≤ (P.comm : ℝ) := by exact_mod_cast hcomm1
      have h3 : (c_deg / 12) * (d : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; linarith
      have hmin_le :=
        mul_le_mul_of_nonneg_right (min_le_left (c_deg / 12) (c_deg / 76800)) (Nat.cast_nonneg d)
      linarith

end Papers.arxiv_2607_08888
