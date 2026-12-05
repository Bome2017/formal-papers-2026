/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.Algorithm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Standing Assumptions, Compact-Domain Sufficiency, Sampling Variance, and SAGA Bounds

Formalizes Assumption 1 (`assump`, Items 1–5 common and Item 6 convex), the deterministic bounded
region sufficiency under compact `dom h` (`sections/03_theory.tex:93`), the explicit mini-batch
second-moment constant `σ_b` (`σ_b = 1` in any real Hilbert space and `σ_b = b` in any normed
vector space), conditional unbiasedness of the SAGA estimator, Lemma `VB` (convex SAGA variance
bound), and Lemma `nonconvexVariance` (nonconvex SAGA variance bound) for `arXiv:2608.12009`.

## Main declarations

- Mini-batch second-moment constant: `SamplingSecondMoment`, `samplingSecondMoment_general`,
  `samplingSecondMoment_innerProductSpace`.
- Assumption 1: `IsAdaBpsgCommon`, `IsAdaBpsgCommon.of_isDGF`,
  `IsAdaBpsgConvex`, and trajectory domain/optimality invariants.
- Compact `dom h` sufficiency (`sections/03_theory.tex:93`):
  `exists_unique_isBregmanProxMin_of_isCompact_dom`, `adaBpsgRun_mem_dom_of_isCompact_dom`,
  `exists_lipschitz_fderiv_of_contDiffOn_isCompact`, `exists_isAdaBpsgCommon_of_isCompact_dom`.
- Unbiasedness & variance bounds: `adaBpsgGradEst_unbiased`, `adaBpsgGradEst_unbiased_apply`,
  `convex_saga_variance_bound`, `nonconvex_saga_variance_bound`.

## Source correspondence

- `sections/03_theory.tex` (, lines 60–95): standing assumptions and compact
  `dom h` localization sufficiency.
- `sections/03_theory.tex` (, lines 110–126) and `sections/10_appendix.tex`
  (lines 125–182): unbiasedness and convex SAGA variance bound.
- `sections/03_theory.tex` (, lines 208–218) and
  `sections/10_appendix.tex` (lines 304–325): nonconvex SAGA variance bound.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2608_12009

/-! ### Without-replacement sampling second-moment bound ( Item 3) -/

section SamplingVariance

/-- **Without-replacement mini-batch second-moment inequality**
(`sections/03_theory.tex:66-76`): `1 ≤ σb` and for all `v : Fin n → StrongDual ℝ E` with average
`vBar = n⁻¹ • ∑ i, v i`,
`𝔼[‖b⁻¹ ∑_{i ∈ B} (v_i - vBar)‖_*^2] ≤ (σb / (b * n)) * ∑_i ‖v_i - vBar‖_*^2`. -/
def SamplingSecondMoment (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n b : ℕ) (σb : ℝ) : Prop :=
  1 ≤ σb ∧
    ∀ v : Fin n → StrongDual ℝ E,
      let vBar : StrongDual ℝ E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
      ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ B : BatchIdx n b, ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - vBar)‖ ^ 2 ≤
        (σb / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i - vBar‖ ^ 2

/-- Definitional unfolding of `SamplingSecondMoment`. -/
theorem samplingSecondMoment_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n b : ℕ) (σb : ℝ) :
    SamplingSecondMoment E n b σb =
      (1 ≤ σb ∧
        ∀ v : Fin n → StrongDual ℝ E,
          let vBar : StrongDual ℝ E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
          ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
              ∑ B : BatchIdx n b, ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - vBar)‖ ^ 2 ≤
            (σb / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i - vBar‖ ^ 2) :=
  (rfl)

/-- **General normed-space bound (`σ_b = b`)**: in any real normed vector space `E`, sampling
without replacement satisfies `SamplingSecondMoment E n b b` whenever `0 < b ≤ n`. -/
theorem samplingSecondMoment_general (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    SamplingSecondMoment E n b b := by
  refine ⟨by exact_mod_cast hb, fun v ↦ ?_⟩
  dsimp only
  set vBar : StrongDual ℝ E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
  have hn : 0 < n := lt_of_lt_of_le hb hbn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hbatch : ∀ B : BatchIdx n b,
      ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - vBar)‖ ^ 2 ≤
        (b : ℝ)⁻¹ * ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2 := by
    intro B
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le), mul_pow]
    have h1 : ‖∑ i ∈ B.val, (v i - vBar)‖ ^ 2 ≤ (∑ i ∈ B.val, ‖v i - vBar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 : (∑ i ∈ B.val, ‖v i - vBar‖) ^ 2 ≤
        (B.val.card : ℝ) * ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [B.card_eq] at h2
    calc ((b : ℝ)⁻¹) ^ 2 * ‖∑ i ∈ B.val, (v i - vBar)‖ ^ 2
        ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
      _ = (b : ℝ)⁻¹ * ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2 := by
          field_simp [hbpos.ne']
  have hsum := Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hbatch B
  have havg := uniform_batch_sum_avg hn hbn (fun i ↦ ‖v i - vBar‖ ^ 2)
  simp only [smul_eq_mul] at havg
  calc ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
        ∑ B : BatchIdx n b, ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - vBar)‖ ^ 2
      ≤ ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ B : BatchIdx n b, (b : ℝ)⁻¹ * ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = (b : ℝ)⁻¹ * (((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ∑ B : BatchIdx n b, ∑ i ∈ B.val, ‖v i - vBar‖ ^ 2) := by
        rw [← Finset.mul_sum]; ring
    _ = (b : ℝ)⁻¹ * (((b : ℝ) / n) * ∑ i : Fin n, ‖v i - vBar‖ ^ 2) := by
        rw [havg]
    _ = ((b : ℝ) / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i - vBar‖ ^ 2 := by
        field_simp [hbpos.ne', hnpos.ne']

/-- **Hilbert-space sharp bound (`σ_b = 1`)** (`sections/03_theory.tex:76`): in any real Hilbert
space `H`, uniform without-replacement sampling satisfies `SamplingSecondMoment H n b 1` whenever
`0 < b ≤ n`. -/
theorem samplingSecondMoment_innerProductSpace (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    SamplingSecondMoment H n b 1 := by
  classical
  refine ⟨le_rfl, fun v ↦ ?_⟩
  dsimp only
  set vBar : StrongDual ℝ H := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
  have hn : 0 < n := lt_of_lt_of_le hb hbn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < Fintype.card (BatchIdx n b) := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_pos.mpr (Nat.choose_pos hbn)
  let e := InnerProductSpace.toDual ℝ H
  let w : Fin n → H := fun i ↦ e.symm (v i - vBar)
  have hw_norm : ∀ i, ‖v i - vBar‖ = ‖w i‖ := fun i ↦ (e.symm.norm_map _).symm
  have hw_sum0 : ∑ i : Fin n, w i = 0 := by
    have hsum_eq : ∑ i : Fin n, (v i - vBar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [vBar, smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul, sub_self]
    rw [← map_sum, hsum_eq, map_zero]
  have hbatch_norm : ∀ B : BatchIdx n b,
      ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - vBar)‖ ^ 2 =
        ((b : ℝ) ^ 2)⁻¹ * ∑ i ∈ B.val, ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ := by
    intro B
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le), mul_pow, inv_pow]
    congr 1
    have hmap : e.symm (∑ i ∈ B.val, (v i - vBar)) = ∑ i ∈ B.val, w i := map_sum _ _ _
    rw [← e.symm.norm_map, hmap, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  simp_rw [hbatch_norm, hw_norm]
  rw [← Finset.mul_sum]
  by_cases hn1 : n = 1
  · subst hn1
    have hb1 : b = 1 := le_antisymm hbn hb
    subst hb1
    have hw0 : ∀ i : Fin 1, w i = 0 := fun i ↦ by
      rw [Fin.eq_zero i]
      simpa using hw_sum0
    have hzero_l : (∑ B : BatchIdx 1 1, ∑ i ∈ B.val, ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun B _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hw0 i, inner_zero_left]
    have hzero_r : (∑ i : Fin 1, ‖w i‖ ^ 2) = 0 := by
      simp [hw0]
    rw [hzero_l, hzero_r, mul_zero, mul_zero, mul_zero]
  · have hn2 : 2 ≤ n := by omega
    have hdiag_split : ∀ B : BatchIdx n b,
        (∑ i ∈ B.val, ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ) =
          (∑ i ∈ B.val, ‖w i‖ ^ 2) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0 := by
      intro B
      have h1 : ∀ i : Fin n, (if i ∈ B.val then ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ else 0) =
          (if i ∈ B.val then ‖w i‖ ^ 2 else 0) +
            ∑ j ∈ Finset.univ.erase i, if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0 := by
        intro i
        by_cases hi : i ∈ B.val
        · simp only [hi, ↓reduceIte, true_and]
          rw [← Finset.add_sum_erase _ _ hi, real_inner_self_eq_norm_sq, add_right_inj]
          have hflt : (Finset.univ.erase i).filter (fun j ↦ j ∈ B.val) = B.val.erase i := by
            ext j; simp [and_comm]
          rw [← Finset.sum_filter, hflt]
        · simp [hi]
      calc ∑ i ∈ B.val, ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ
          = ∑ i : Fin n, if i ∈ B.val then ∑ j ∈ B.val, ⟪w i, w j⟫_ℝ else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext i; simp
        _ = ∑ i : Fin n, ((if i ∈ B.val then ‖w i‖ ^ 2 else 0) +
              ∑ j ∈ Finset.univ.erase i, if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0) :=
            Finset.sum_congr rfl fun i _ ↦ h1 i
        _ = (∑ i : Fin n, if i ∈ B.val then ‖w i‖ ^ 2 else 0) +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0 := Finset.sum_add_distrib
        _ = (∑ i ∈ B.val, ‖w i‖ ^ 2) +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0 := by
              congr 1; rw [← Finset.sum_filter]; congr 1; ext i; simp
    simp_rw [hdiag_split, Finset.sum_add_distrib]
    have hdiag_avg :
        ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ * ∑ B : BatchIdx n b, ∑ i ∈ B.val, ‖w i‖ ^ 2 =
          ((b : ℝ) / n) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      simpa only [smul_eq_mul] using uniform_batch_sum_avg hn hbn (fun i ↦ ‖w i‖ ^ 2)
    have hoff_swap :
        (∑ B : BatchIdx n b, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card : ℝ) *
              ⟪w i, w j⟫_ℝ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hpair_val : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card : ℝ) =
          ((b : ℝ) * ((b : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (Fintype.card (BatchIdx n b) : ℝ) := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hnat : ((n : ℝ) * ((n - 1 : ℕ) : ℝ) *
            ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card : ℝ)) =
          (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (Fintype.card (BatchIdx n b) : ℝ) := by
        exact_mod_cast card_filter_pair_mem_batchIdx (n := n) (b := b) hij
      have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hb, Nat.cast_one]
      rw [hcast_n, hcast_b] at hnat
      field_simp [hnpos.ne', hn1_pos.ne']
      linarith
    have hoff_val :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card : ℝ) *
              ⟪w i, w j⟫_ℝ) =
          (((b : ℝ) * ((b : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (Fintype.card (BatchIdx n b) : ℝ)) * (-∑ i : Fin n, ‖w i‖ ^ 2) := by
      have hcongr : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ((Finset.univ.filter (fun B : BatchIdx n b ↦ i ∈ B.val ∧ j ∈ B.val)).card : ℝ) *
              ⟪w i, w j⟫_ℝ) =
          (((b : ℝ) * ((b : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (Fintype.card (BatchIdx n b) : ℝ)) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪w i, w j⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hpair_val i j hj]
      rw [hcongr]
      congr 1
      have hrow : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, ⟪w i, w j⟫_ℝ) = -‖w i‖ ^ 2 := by
        intro i
        have hi_sum : (∑ j ∈ Finset.univ.erase i, w j) = -w i := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
          rw [hw_sum0] at hadd
          exact eq_neg_of_add_eq_zero_right hadd
        rw [← inner_sum, hi_sum, inner_neg_right, real_inner_self_eq_norm_sq]
      simp_rw [hrow, Finset.sum_neg_distrib]
    have htotal :
        ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
          ((∑ B : BatchIdx n b, ∑ i ∈ B.val, ‖w i‖ ^ 2) +
            ∑ B : BatchIdx n b, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              if i ∈ B.val ∧ j ∈ B.val then ⟪w i, w j⟫_ℝ else 0) =
          ((b : ℝ) * ((n : ℝ) - b) / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ i : Fin n, ‖w i‖ ^ 2 := by
      rw [mul_add, hdiag_avg, hoff_swap, hoff_val]
      field_simp [hcard_pos.ne', hnpos.ne', hn1_pos.ne']
      ring
    rw [mul_left_comm ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ ((b : ℝ) ^ 2)⁻¹ _, htotal]
    have hcoef :
        ((b : ℝ) ^ 2)⁻¹ * ((b : ℝ) * ((n : ℝ) - b) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
          1 / ((b : ℝ) * n) := by
      have hbnr : (b : ℝ) ≤ n := by exact_mod_cast hbn
      have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb
      rw [show ((b : ℝ) ^ 2)⁻¹ * ((b : ℝ) * ((n : ℝ) - b) / ((n : ℝ) * ((n : ℝ) - 1))) =
          ((n : ℝ) - b) / ((n : ℝ) - 1) * (1 / ((b : ℝ) * n)) by
        field_simp [hbpos.ne', hnpos.ne', hn1_pos.ne']]
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [div_le_one hn1_pos]
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end SamplingVariance

/-! ### Standing Assumption 1 and compact `dom h` sufficiency -/

section Assumptions

/-- **Common Assumption 1 ( Items 1–5)** (`sections/03_theory.tex:61-82`):
geometry and unique Bregman prox existence (`Ωdiff ⊆ Ωsc`), deterministic bounded convex region
`D`, uniform without-replacement mini-batch second-moment constant `σ_b ≥ 1`, upper relative
smoothness of `f` wrt `ψ` with constant `Lbar`, and `M`-Lipschitz component gradients on `D`. -/
structure IsAdaBpsgCommon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K n b : ℕ) (hbn : b ≤ n) (X D Ωsc Ωdiff : Set E) (f : Fin n → E → ℝ) (h : E → EReal)
    (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ) (m : ℕ) : Prop where
  hn : 0 < n
  hb : 0 < b
  hm : 1 ≤ m
  hα : 0 < α
  hθ : 0 < θ
  hηMin : 0 < ηMin
  hηMinMax : ηMin ≤ ηMax
  hη₀ : η₀ ∈ Set.Icc ηMin ηMax
  hLbar : 0 < Lbar
  hLubar : 0 ≤ Lubar
  hM : 0 ≤ M
  hσb : 1 ≤ σb
  hX_ne : X.Nonempty
  hX_conv : Convex ℝ X
  hX_open : IsOpen X
  hf_diff : ∀ i : Fin n, ∀ x ∈ X, DifferentiableAt ℝ (f i) x
  hf_cont : ∀ i : Fin n, ContinuousOn (fderiv ℝ (f i)) X
  hD_ne : D.Nonempty
  hD_conv : Convex ℝ D
  hD_bdd : Bornology.IsBounded D
  hDX : D ⊆ X
  hDΩsc : D ⊆ Ωsc
  hx₀_mem_D : x₀ ∈ D
  hx₀_mem_diff : x₀ ∈ Ωdiff
  hx₀_dom : h x₀ ≠ ⊤
  hdgf : IsDGFOn Ωsc Ωdiff ψ
  hprop : TauCeti.IsProper h
  hlsc : LowerSemicontinuous h
  hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}
  hdom_sc : {u : E | h u ≠ ⊤} ⊆ Ωsc
  hprox_ex : ∀ x ∈ D, ∀ g : StrongDual ℝ E, ∀ η ∈ Set.Icc ηMin ηMax,
    ∃ xPlus, IsBregmanProxMin ψ h g η x xPlus ∧ xPlus ∈ Ωdiff
  hrun_mem_D : ∀ ω : BatchSeq K n b, ∀ k ≤ K,
    (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ D ∧
      ∀ i : Fin n, (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i ∈ D
  hsampling : SamplingSecondMoment E n b σb
  hrel_smooth : Optimization.IsRelativelySmoothOn (D ∩ Ωdiff) Lbar ψ (finiteSumObj f)
  hrel_weak : Optimization.IsRelativelyWeaklyConvexOn (D ∩ Ωdiff) Lubar ψ (finiteSumObj f)
  hcomp_lip : ∀ i : Fin n, ∀ x ∈ D, ∀ y ∈ D,
    ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ M * ‖x - y‖

/-- Constructor for `IsAdaBpsgCommon` from a global `C¹` `1`-strongly convex `IsDGF ψ` and
`IsSmoothAdaptableOn X Lbar Lubar ψ (finiteSumObj f)` (`Ωsc = Ωdiff = Set.univ`). -/
theorem IsAdaBpsgCommon.of_isDGF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n b : ℕ} {hbn : b ≤ n} {X D : Set E} {f : Fin n → E → ℝ} {h : E → EReal}
    {ψ : E → ℝ} {x₀ : E} {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hn : 0 < n) (hb : 0 < b) (hm : 1 ≤ m) (hα : 0 < α) (hθ : 0 < θ)
    (hηMin : 0 < ηMin) (hηMinMax : ηMin ≤ ηMax) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (hM : 0 ≤ M) (hf_diff : ∀ i : Fin n, ∀ x ∈ X, DifferentiableAt ℝ (f i) x)
    (hf_cont : ∀ i : Fin n, ContinuousOn (fderiv ℝ (f i)) X)
    (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) (hDX : D ⊆ X)
    (hx₀_mem_D : x₀ ∈ D) (hx₀_dom : h x₀ ≠ ⊤)
    (hψ : IsDGF ψ) (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hprox_ex : ∀ x ∈ D, ∀ g : StrongDual ℝ E, ∀ η ∈ Set.Icc ηMin ηMax,
      ∃ xPlus, IsBregmanProxMin ψ h g η x xPlus)
    (hrun_mem_D : ∀ ω : BatchSeq K n b, ∀ k ≤ K,
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ D ∧
        ∀ i : Fin n, (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i ∈ D)
    (hsampling : SamplingSecondMoment E n b σb)
    (hsa : IsSmoothAdaptableOn X Lbar Lubar ψ (finiteSumObj f))
    (hcomp_lip : ∀ i : Fin n, ∀ x ∈ D, ∀ y ∈ D,
      ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ M * ‖x - y‖) :
    IsAdaBpsgCommon K n b hbn X D Set.univ Set.univ f h ψ x₀ η₀ ηMin ηMax α θ
      Lbar Lubar M σb m := by
  have hsa' := isSmoothAdaptableOn_iff.mp hsa
  refine
    { hn := hn, hb := hb, hm := hm, hα := hα, hθ := hθ,
      hηMin := hηMin, hηMinMax := hηMinMax, hη₀ := hη₀,
      hLbar := hsa'.1, hLubar := hsa'.2.1, hM := hM, hσb := hsampling.1,
      hX_ne := hsa'.2.2.1, hX_conv := hsa'.2.2.2.1, hX_open := hsa'.2.2.2.2.1,
      hf_diff := hf_diff, hf_cont := hf_cont,
      hD_ne := hD_ne, hD_conv := hD_conv, hD_bdd := hD_bdd,
      hDX := hDX, hDΩsc := subset_univ _,
      hx₀_mem_D := hx₀_mem_D, hx₀_mem_diff := mem_univ _, hx₀_dom := hx₀_dom,
      hdgf := hψ.isDGFOn, hprop := hprop, hlsc := hlsc, hepi := hepi,
      hdom_sc := subset_univ _,
      hprox_ex := fun x hx g η hη ↦ let ⟨u, hu⟩ := hprox_ex x hx g η hη; ⟨u, hu, mem_univ _⟩,
      hrun_mem_D := hrun_mem_D, hsampling := hsampling,
      hrel_smooth := hsa.isRelativelySmoothOn_subset (inter_subset_left.trans hDX),
      hrel_weak := fun x hx y hy ↦
        hsa'.2.2.2.2.2.2.2.2 x (hDX hx.1) y (hDX hy.1),
      hcomp_lip := hcomp_lip }

/-- **Convex Assumption 1 ( Item 6 and convex optimal solution)**
(`sections/03_theory.tex:65, 83-90, 98`). -/
structure IsAdaBpsgConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (D : Set E) (f : Fin n → E → ℝ) (h : E → EReal) (M : ℝ) (xStar : E) : Prop where
  hxStar_mem_D : xStar ∈ D
  hxStar_min : IsMinOn (compositeObj (finiteSumObj f) h) Set.univ xStar
  hf_conv : ∀ i : Fin n, ConvexOn ℝ D (f i)
  hf_self_bound : ∀ i : Fin n, ∀ x ∈ D, ∀ y ∈ D,
    ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ^ 2 ≤
      2 * M * (f i x - f i y - fderiv ℝ (f i) y (x - y))

section CommonInvariants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal}
  {ψ : E → ℝ} {x₀ : E} {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}

theorem IsAdaBpsgCommon.bregmanProx_spec
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    {x : E} (hx : x ∈ D) (g : StrongDual ℝ E) {η : ℝ} (hη : η ∈ Set.Icc ηMin ηMax) :
    IsBregmanProxMin ψ h g η x (bregmanProx ψ h g η x) ∧
      bregmanProx ψ h g η x ∈ Ωdiff ∧
      h (bregmanProx ψ h g η x) ≠ ⊤ := by
  obtain ⟨u, hmin, hu_diff⟩ := hcom.hprox_ex x hx g η hη
  have heq : bregmanProx ψ h g η x = u :=
    bregmanProx_eq_of_isBregmanProxMin (isDGFOn_iff.mp hcom.hdgf).2.2.2.2.2 hcom.hprop
      hcom.hepi hcom.hdom_sc (lt_of_lt_of_le hcom.hηMin hη.1) hmin
  rw [heq]
  have hmin' : IsBregmanProxMin ψ h g η x u := hmin
  refine ⟨hmin', hu_diff, ?_⟩
  obtain ⟨v₀, hv₀⟩ := hcom.hprop.exists_ne_top
  intro htop
  have hle := isBregmanProxMin_iff.mp hmin' v₀
  rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def, htop,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff,
    ← EReal.coe_toReal hv₀ (hcom.hprop.ne_bot v₀)] at hle
  simp only [← EReal.coe_add, EReal.coe_ne_top] at hle

theorem IsAdaBpsgCommon.adaBpsgRun_mem_diff_and_dom
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (ω : BatchSeq K n b) :
    ∀ k ≤ K,
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ Ωdiff ∧
      h (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ≠ ⊤ ∧
      (∀ i : Fin n, (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i ∈ Ωdiff ∧
        h ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) ≠ ⊤) := by
  intro k hk
  induction k with
  | zero =>
    simp only [adaBpsgRun_def, adaBpsgSeq_zero, adaBpsgInit_x, adaBpsgInit_phi]
    exact ⟨hcom.hx₀_mem_diff, hcom.hx₀_dom, fun _ ↦ ⟨hcom.hx₀_mem_diff, hcom.hx₀_dom⟩⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hx_diff, hx_dom, hphi_ih⟩
    have hx_D : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ D :=
      (hcom.hrun_mem_D ω k (Nat.le_of_succ_le hk)).1
    have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hcom.hη₀ m ω k
    have hprox := hcom.bregmanProx_spec hx_D
      (adaBpsgGradEst f (extendBatchSeq hbn ω k)
        (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k))
      hη_mem
    have hx_succ : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x =
        bregmanProx ψ h
          (adaBpsgGradEst f (extendBatchSeq hbn ω k)
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k))
          (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x := by
      rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, ← adaBpsgRun_def,
        ← adaBpsgStepSizeRun_def]
    refine ⟨hx_succ ▸ hprox.2.1, hx_succ ▸ hprox.2.2, fun i ↦ ?_⟩
    rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_phi, ← adaBpsgRun_def]
    split_ifs
    · exact ⟨hx_diff, hx_dom⟩
    · exact hphi_ih i

theorem IsAdaBpsgConvex.h_xStar_ne_top
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    {xStar : E} (hcv : IsAdaBpsgConvex D f h M xStar) :
    h xStar ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hcom.hprop.exists_ne_top
  intro htop
  have hle := isMinOn_univ_iff.mp hcv.hxStar_min u₀
  rw [compositeObj_def, compositeObj_def, htop, EReal.coe_add_top, top_le_iff,
    ← EReal.coe_toReal hu₀ (hcom.hprop.ne_bot u₀)] at hle
  simp only [← EReal.coe_add, EReal.coe_ne_top] at hle

theorem IsAdaBpsgConvex.neg_finiteSumGrad_mem_subdifferential
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    {xStar : E} (hcv : IsAdaBpsgConvex D f h M xStar) :
    -finiteSumGrad f xStar ∈
      TauCeti.subdifferential TauCeti.strongDualPairing h xStar := by
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (f i) xStar :=
    fun i ↦ hcom.hf_diff i xStar (hcom.hDX hcv.hxStar_mem_D)
  rw [← fderiv_finiteSumObj hdiff]
  exact neg_fderiv_mem_subdifferential_of_isMin hcom.hprop hcom.hepi hcv.hxStar_min
    (hasFDerivAt_finiteSumObj hdiff).differentiableAt

end CommonInvariants

end Assumptions

/-! ### Compact `dom h` sufficiency (`sections/03_theory.tex:93`) -/

section CompactDomSufficiency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- If `h : E → EReal` is proper and lower semicontinuous, then `u ↦ (h u).toReal` is lower
semicontinuous on any subset `D ⊆ {u | h u ≠ ⊤}`. -/
theorem lowerSemicontinuousOn_toReal_of_isProper {h : E → EReal} {D : Set E}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h) (hD : D ⊆ {u | h u ≠ ⊤}) :
    LowerSemicontinuousOn (fun u ↦ (h u).toReal) D := by
  intro x hx y hy
  have hx_top : h x ≠ ⊤ := hD hx
  have hx_bot : h x ≠ ⊥ := hprop.ne_bot x
  have hyE : (y : EReal) < h x := by
    rw [← EReal.coe_toReal hx_top hx_bot, EReal.coe_lt_coe_iff]
    exact hy
  have hnhds : ∀ᶠ z in 𝓝 x, (y : EReal) < h z := hlsc x (y : EReal) hyE
  refine ((hnhds.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono ?_
  rintro z ⟨hz_lt, hzD⟩
  have hz_top : h z ≠ ⊤ := hD hzD
  have hz_bot : h z ≠ ⊥ := hprop.ne_bot z
  rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_lt_coe_iff] at hz_lt
  exact hz_lt

/-- **Compact-domain existence & uniqueness of Bregman proximal minimizers**
(`sections/03_theory.tex:93`): if `D := {u | h u ≠ ⊤}` is nonempty and compact, `h` is proper
and lower semicontinuous with convex epigraph, `ψ` is `1`-strongly convex on `D`, continuous on `D`,
and differentiable at `xk`, and `0 < η`, then `compositeBregmanProxObj ψ h g η xk` attains a unique
global minimizer in `D`. -/
theorem exists_unique_isBregmanProxMin_of_isCompact_dom {Ωsc : Set E} {ψ : E → ℝ} {h : E → EReal}
    {g : StrongDual ℝ E} {η : ℝ} {xk : E}
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hcomp : IsCompact {u : E | h u ≠ ⊤}) (hne : ({u : E | h u ≠ ⊤} : Set E).Nonempty)
    (hdom_sc : {u : E | h u ≠ ⊤} ⊆ Ωsc)
    (hψ_sc : TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ) (hψ_cont : ContinuousOn ψ {u : E | h u ≠ ⊤})
    (hη : 0 < η) :
    ∃! xPlus, IsBregmanProxMin ψ h g η xk xPlus ∧ xPlus ∈ {u : E | h u ≠ ⊤} := by
  let D : Set E := {u : E | h u ≠ ⊤}
  let φ : E → ℝ := fun u ↦ (h u).toReal + g u + η⁻¹ * bregmanDivergence ψ u xk
  have hφ_lsc : LowerSemicontinuousOn φ D := by
    have hh_lsc : LowerSemicontinuousOn (fun u ↦ (h u).toReal) D :=
      lowerSemicontinuousOn_toReal_of_isProper hprop hlsc Subset.rfl
    have hg_cont : ContinuousOn (fun u ↦ g u) D := g.continuous.continuousOn
    have hb_cont : ContinuousOn (fun u ↦ η⁻¹ * bregmanDivergence ψ u xk) D := by
      have hsub : ContinuousOn (fun u ↦ ψ u - ψ xk - fderiv ℝ ψ xk (u - xk)) D :=
        (hψ_cont.sub continuousOn_const).sub
          ((fderiv ℝ ψ xk).continuous.comp (continuous_id.sub continuous_const)).continuousOn
      exact ((continuousOn_const : ContinuousOn (fun _ : E ↦ η⁻¹) D).mul hsub).congr
        fun u _ ↦ by simp only [Pi.mul_apply, bregmanDivergence_def]
    exact (hh_lsc.add hg_cont.lowerSemicontinuousOn).add hb_cont.lowerSemicontinuousOn
  obtain ⟨xPlus, hxPlus_D, hxPlus_min⟩ := hφ_lsc.exists_isMinOn hne hcomp
  have hxPlus_prox : IsBregmanProxMin ψ h g η xk xPlus := by
    rw [isBregmanProxMin_iff]
    intro u
    by_cases hu : u ∈ D
    · have hle := hxPlus_min hu
      have hx_top : h xPlus ≠ ⊤ := hxPlus_D
      have hx_bot : h xPlus ≠ ⊥ := hprop.ne_bot xPlus
      have hu_top : h u ≠ ⊤ := hu
      have hu_bot : h u ≠ ⊥ := hprop.ne_bot u
      rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
        ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hu_top hu_bot,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hle
    · have hutop : h u = ⊤ := not_not.mp hu
      rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def, hutop,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  refine ⟨xPlus, ⟨hxPlus_prox, hxPlus_D⟩, fun y hy ↦ ?_⟩
  exact unique_isBregmanProxMin_of_isStronglyConvexWrt hψ_sc hprop hepi hdom_sc hη
    hy.1 hxPlus_prox

/-- Under compact `dom h`, if `x₀ ∈ dom h` and `0 < ηMin ≤ ηMax`, then every Ada-BPSG iterate
`x_k` and SAGA table point `φ_i^k` stays deterministically in `D = {u | h u ≠ ⊤}` for all `ω` and
all `k` (`sections/03_theory.tex:93`). -/
theorem adaBpsgRun_mem_dom_of_isCompact_dom {K n b : ℕ} (hbn : b ≤ n) {Ωsc : Set E}
    (f : Fin n → E → ℝ) {h : E → EReal} {ψ : E → ℝ} {x₀ : E} {η₀ ηMin ηMax α θ : ℝ} (m : ℕ)
    (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hcomp : IsCompact {u : E | h u ≠ ⊤}) (hdom_sc : {u : E | h u ≠ ⊤} ⊆ Ωsc)
    (hψ_sc : TauCeti.IsStronglyConvexWrt Ωsc norm 1 ψ) (hψ_cont : ContinuousOn ψ {u : E | h u ≠ ⊤})
    (hx₀ : h x₀ ≠ ⊤) (ω : BatchSeq K n b) (k : ℕ) :
    h (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ≠ ⊤ ∧
      ∀ i : Fin n, h ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i) ≠ ⊤ := by
  have hne : ({u : E | h u ≠ ⊤} : Set E).Nonempty := ⟨x₀, hx₀⟩
  induction k with
  | zero =>
    simp only [adaBpsgRun_def, adaBpsgSeq_zero, adaBpsgInit_x, adaBpsgInit_phi]
    exact ⟨hx₀, fun _ ↦ hx₀⟩
  | succ k ih =>
    have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f h ψ x₀ (α := α) (θ := θ) hη₀ m ω k
    have hη_pos : 0 < adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k :=
      lt_of_lt_of_le hηMin hη_mem.1
    obtain ⟨xPlus, ⟨hmin, hxPlus⟩, _⟩ :=
      exists_unique_isBregmanProxMin_of_isCompact_dom hprop hlsc hepi hcomp hne hdom_sc
        hψ_sc hψ_cont hη_pos
        (g := adaBpsgGradEst f (extendBatchSeq hbn ω k)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k))
        (xk := (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x)
    have hx_succ : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x =
        bregmanProx ψ h
          (adaBpsgGradEst f (extendBatchSeq hbn ω k)
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k))
          (adaBpsgStepSizeRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x := by
      rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, ← adaBpsgRun_def,
        ← adaBpsgStepSizeRun_def]
    have heq : (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x = xPlus :=
      hx_succ.trans (bregmanProx_eq_of_isBregmanProxMin hψ_sc hprop hepi hdom_sc hη_pos hmin)
    refine ⟨heq ▸ hxPlus, fun i ↦ ?_⟩
    rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_phi, ← adaBpsgRun_def]
    split_ifs
    · exact ih.1
    · exact ih.2 i

/-- **Uniform component-gradient Lipschitz constant on compact convex `D`**
(`sections/03_theory.tex:93`): if `D ⊆ X` is compact and convex on an open set `X`, and each `f_i`
is `C²` on `X`, then there exists a finite `M ≥ 0` such that every `∇f_i` is `M`-Lipschitz on
`D`. -/
theorem exists_lipschitz_fderiv_of_contDiffOn_isCompact {n : ℕ} {X D : Set E}
    (hXopen : IsOpen X) (hDcomp : IsCompact D) (hDconv : Convex ℝ D) (hDX : D ⊆ X)
    {f : Fin n → E → ℝ} (hfC2 : ∀ i : Fin n, ContDiffOn ℝ 2 (f i) X) :
    ∃ M ≥ 0, ∀ i : Fin n, ∀ x ∈ D, ∀ y ∈ D,
      ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ M * ‖x - y‖ := by
  have hbound : ∀ i : Fin n, ∃ M_i ≥ 0, ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ (f i)) z‖ ≤ M_i := by
    intro i
    have hcont2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ (f i)) z‖) D := by
      have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (f i))) X :=
        (((hfC2 i).fderiv_of_isOpen hXopen (m := 1) (by norm_num)).fderiv_of_isOpen hXopen
          (m := 0) (by norm_num)).continuousOn
      exact (hcont.mono hDX).norm
    rcases D.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, le_rfl, fun _ hz ↦ False.elim hz⟩
    · obtain ⟨z₀, _, hmax⟩ := hDcomp.exists_isMaxOn (by assumption) hcont2
      refine ⟨max ‖fderiv ℝ (fderiv ℝ (f i)) z₀‖ 0, le_max_right _ _, fun z hz ↦ ?_⟩
      exact (hmax hz).trans (le_max_left _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact Finset.univ_nonempty
    choose M_i hM_nn hM_bd using hbound
    let M : ℝ := (Finset.univ : Finset (Fin n)).sup' hne M_i
    have hM_ge0 : 0 ≤ M :=
      (hM_nn ⟨0, hn⟩).trans (Finset.le_sup' M_i (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    refine ⟨M, hM_ge0, fun i x hx y hy ↦ ?_⟩
    have hdiff2 : ∀ z ∈ D,
        HasFDerivWithinAt (fderiv ℝ (f i)) (fderiv ℝ (fderiv ℝ (f i)) z) D z := by
      intro z hz
      have hc2 : ContDiffAt ℝ 2 (f i) z := (hfC2 i).contDiffAt (hXopen.mem_nhds (hDX hz))
      have hc1 : ContDiffAt ℝ 1 (fderiv ℝ (f i)) z := hc2.fderiv_right (m := 1) (by norm_num)
      exact (hc1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hle : ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≤ M * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff2
        (fun z hz ↦ (hM_bd i z hz).trans (Finset.le_sup' M_i (Finset.mem_univ i))) hDconv hx hy
    rwa [norm_sub_rev y x, norm_sub_rev (fderiv ℝ (f i) y) _] at hle

/-- **Compact `dom h` sufficiency (`sections/03_theory.tex:93`)**: when `D := {u | h u ≠ ⊤}` is
nonempty and compact inside `X ∩ Ωdiff`, `h` is proper, lower semicontinuous with convex epigraph,
`ψ` is an `IsDGFOn Ωsc Ωdiff ψ` continuous on `D`, and each `f_i` is `C²` on open convex `X`,
every Assumption 1 common condition holds for some finite `M ≥ 0` without assuming trajectory
boundedness a priori. -/
theorem exists_isAdaBpsgCommon_of_isCompact_dom {K n b : ℕ} (hbn : b ≤ n)
    {X Ωsc Ωdiff : Set E} {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar σb : ℝ} (m : ℕ)
    (hn : 0 < n) (hb : 0 < b) (hm : 1 ≤ m) (hα : 0 < α) (hθ : 0 < θ)
    (hηMin : 0 < ηMin) (hηMinMax : ηMin ≤ ηMax) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (hLbar : 0 < Lbar) (hLubar : 0 ≤ Lubar)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_open : IsOpen X)
    (hf_C2 : ∀ i : Fin n, ContDiffOn ℝ 2 (f i) X)
    (hprop : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hepi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hcomp : IsCompact {u : E | h u ≠ ⊤})
    (hDX : {u : E | h u ≠ ⊤} ⊆ X) (hD_diff : {u : E | h u ≠ ⊤} ⊆ Ωdiff)
    (hx₀ : h x₀ ≠ ⊤) (hdgf : IsDGFOn Ωsc Ωdiff ψ) (hψ_cont : ContinuousOn ψ {u : E | h u ≠ ⊤})
    (hsampling : SamplingSecondMoment E n b σb)
    (hrel_smooth : Optimization.IsRelativelySmoothOn ({u : E | h u ≠ ⊤} ∩ Ωdiff) Lbar ψ
      (finiteSumObj f))
    (hrel_weak : Optimization.IsRelativelyWeaklyConvexOn ({u : E | h u ≠ ⊤} ∩ Ωdiff) Lubar ψ
      (finiteSumObj f)) :
    ∃ M ≥ 0, IsAdaBpsgCommon K n b hbn X {u : E | h u ≠ ⊤} Ωsc Ωdiff f h ψ x₀
      η₀ ηMin ηMax α θ Lbar Lubar M σb m := by
  let D : Set E := {u : E | h u ≠ ⊤}
  have hD_conv : Convex ℝ D := TauCeti.convex_setOf_ne_top hepi
  obtain ⟨M, hM, hcomp_lip⟩ :=
    exists_lipschitz_fderiv_of_contDiffOn_isCompact hX_open hcomp hD_conv hDX hf_C2
  have hdgf' := isDGFOn_iff.mp hdgf
  have hdom_sc : D ⊆ Ωsc := hD_diff.trans hdgf'.2.2.1
  have hf_diff : ∀ i : Fin n, ∀ x ∈ X, DifferentiableAt ℝ (f i) x := fun i x hx ↦
    ((hf_C2 i).contDiffAt (hX_open.mem_nhds hx)).differentiableAt (by norm_num)
  have hf_cont : ∀ i : Fin n, ContinuousOn (fderiv ℝ (f i)) X := fun i x hx ↦
    (((hf_C2 i).contDiffAt (hX_open.mem_nhds hx)).fderiv_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  have hprox_ex : ∀ x ∈ D, ∀ g : StrongDual ℝ E, ∀ η ∈ Set.Icc ηMin ηMax,
      ∃ xPlus, IsBregmanProxMin ψ h g η x xPlus ∧ xPlus ∈ Ωdiff := by
    intro x _ g η hη
    obtain ⟨xPlus, ⟨hmin, hxPlus_D⟩, _⟩ :=
      exists_unique_isBregmanProxMin_of_isCompact_dom hprop hlsc hepi hcomp ⟨x₀, hx₀⟩ hdom_sc
        hdgf'.2.2.2.2.2 hψ_cont (lt_of_lt_of_le hηMin hη.1)
    exact ⟨xPlus, hmin, hD_diff hxPlus_D⟩
  have hrun_mem_D : ∀ ω : BatchSeq K n b, ∀ k ≤ K,
      (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).x ∈ D ∧
        ∀ i : Fin n, (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k).phi i ∈ D :=
    fun ω k _ ↦ adaBpsgRun_mem_dom_of_isCompact_dom hbn f m hηMin hη₀ hprop hlsc hepi hcomp
      hdom_sc hdgf'.2.2.2.2.2 hψ_cont hx₀ ω k
  refine ⟨M, hM, {
    hn := hn, hb := hb, hm := hm, hα := hα, hθ := hθ,
    hηMin := hηMin, hηMinMax := hηMinMax, hη₀ := hη₀,
    hLbar := hLbar, hLubar := hLubar, hM := hM, hσb := hsampling.1,
    hX_ne := hX_ne, hX_conv := hX_conv, hX_open := hX_open,
    hf_diff := hf_diff, hf_cont := hf_cont,
    hD_ne := ⟨x₀, hx₀⟩, hD_conv := hD_conv, hD_bdd := hcomp.isBounded,
    hDX := hDX, hDΩsc := hdom_sc,
    hx₀_mem_D := hx₀, hx₀_mem_diff := hD_diff hx₀, hx₀_dom := hx₀,
    hdgf := hdgf, hprop := hprop, hlsc := hlsc, hepi := hepi, hdom_sc := hdom_sc,
    hprox_ex := hprox_ex, hrun_mem_D := hrun_mem_D,
    hsampling := hsampling, hrel_smooth := hrel_smooth, hrel_weak := hrel_weak,
    hcomp_lip := hcomp_lip }⟩

end CompactDomSufficiency

/-! ### Conditional unbiasedness and SAGA variance bounds (, nonconvex) -/

section VarianceBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Conditional unbiasedness (pointwise)** (`sections/03_theory.tex:111-114`,
`sections/10_appendix.tex:125-145`): for every trajectory `ω` and `k : Fin K`,
`𝔼_k[∇̃_k](ω) = finiteSumGrad f x_k(ω)`. -/
theorem adaBpsgGradEst_unbiased_apply {K n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k |
        batchFiltration K n b k.val] ω =
      finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x := by
  have hpref : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
      adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k =
        adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k :=
    fun ω₁ ω₂ hp ↦ adaBpsgGradEstRun_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp
  rw [condExp_batchSeqMeasure_apply hbn k hpref ω]
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hterm : ∀ B : BatchIdx n b,
      adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k =
        (b : ℝ)⁻¹ • ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) + st.mu := by
    intro B
    rw [adaBpsgGradEstRun_def, Function.update_self, adaBpsgRun_update_lt, adaBpsgGradEst_def]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ]
  have hcard_ne : (Fintype.card (BatchIdx n b) : ℝ) ≠ 0 := by
    rw [fintype_card_batchIdx]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  rw [inv_smul_smul₀ hcard_ne, ← Finset.smul_sum, smul_comm,
    uniform_batch_sum_avg hn hbn (fun i ↦ fderiv ℝ (f i) st.x - st.gradTable i), smul_smul]
  have hbn_mul : (b : ℝ)⁻¹ * ((b : ℝ) / n) = (n : ℝ)⁻¹ := by
    have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    field_simp [hbpos.ne']
  rw [hbn_mul, Finset.sum_sub_distrib, smul_sub,
    adaBpsgRun_mu_eq_avg_gradTable, finiteSumGrad_def]
  have hgt : ∀ i : Fin n, st.gradTable i = fderiv ℝ (f i) (st.phi i) :=
    adaBpsgRun_gradTable_eq_fderiv hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  simp_rw [hgt]
  abel

/-- **Conditional unbiasedness (`a.e.` form)** (, `sections/03_theory.tex:111-114`):
`𝔼_k[∇̃_k] =ᵐ[batchSeqMeasure K n b] ω ↦ finiteSumGrad f x_k(ω)`. -/
theorem adaBpsgGradEst_unbiased {K n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b ≤ n)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (k : Fin K) :
    (batchSeqMeasure K n b)[
        fun ω ↦ adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k |
        batchFiltration K n b k.val] =ᵐ[batchSeqMeasure K n b]
      fun ω ↦ finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x :=
  ae_eq_iff_forall_batchSeqMeasure.mpr fun ω ↦
    adaBpsgGradEst_unbiased_apply hn hb hbn f h ψ x₀ η₀ ηMin ηMax α θ m k ω

/-- Under `IsAdaBpsgCommon`, `𝔼_k[∇̃_k] = ∇f(x_k)` in terms of `fderiv ℝ (finiteSumObj f)`. -/
theorem adaBpsgGradEst_unbiased_fderiv {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k |
        batchFiltration K n b k.val] ω =
      fderiv ℝ (finiteSumObj f) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x := by
  rw [adaBpsgGradEst_unbiased_apply hcom.hn hcom.hb hbn f h ψ x₀ η₀ ηMin ηMax α θ m k ω]
  exact (fderiv_finiteSumObj fun i ↦
    hcom.hf_diff i _ (hcom.hDX (hcom.hrun_mem_D ω k.val k.isLt.le).1)).symm

private lemma sum_sub_avg_norm_sq_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (hn : 0 < n) (a : Fin n → V) :
    ∑ i : Fin n, ‖a i - (n : ℝ)⁻¹ • ∑ j : Fin n, a j‖ ^ 2 ≤ 4 * ∑ i : Fin n, ‖a i‖ ^ 2 := by
  set aBar : V := (n : ℝ)⁻¹ • ∑ j : Fin n, a j
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpoint : ∀ i : Fin n, ‖a i - aBar‖ ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖aBar‖ ^ 2 := by
    intro i
    have htri : ‖a i - aBar‖ ≤ ‖a i‖ + ‖aBar‖ := norm_sub_le _ _
    have hsq : ‖a i - aBar‖ ^ 2 ≤ (‖a i‖ + ‖aBar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (‖a i‖ + ‖aBar‖) ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖aBar‖ ^ 2 := by
      have : 0 ≤ (‖a i‖ - ‖aBar‖) ^ 2 := sq_nonneg _
      linarith
    exact hsq.trans hquad
  have hsum : ∑ i : Fin n, ‖a i - aBar‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖a i‖ ^ 2 + 2 * (n : ℝ) * ‖aBar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖a i - aBar‖ ^ 2
        ≤ ∑ i : Fin n, (2 * ‖a i‖ ^ 2 + 2 * ‖aBar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = 2 * ∑ i : Fin n, ‖a i‖ ^ 2 + 2 * (n : ℝ) * ‖aBar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have haBar_norm : ‖aBar‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖a j‖ ^ 2 := by
    have h1 : ‖aBar‖ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖a j‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnpos.le)
    have h2 : ‖aBar‖ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖a j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ j : Fin n, ‖a j‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖a j‖ ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun j ↦ ‖a j‖))
    calc ‖aBar‖ ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 * (∑ j : Fin n, ‖a j‖) ^ 2 := by
          simpa [mul_pow] using h2
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ j : Fin n, ‖a j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖a j‖ ^ 2 := by
          field_simp [hnpos.ne']
  have hn_aBar : (n : ℝ) * ‖aBar‖ ^ 2 ≤ ∑ j : Fin n, ‖a j‖ ^ 2 := by
    calc (n : ℝ) * ‖aBar‖ ^ 2 ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖a j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left haBar_norm hnpos.le
      _ = ∑ j : Fin n, ‖a j‖ ^ 2 := by field_simp [hnpos.ne']
  linarith

private lemma saga_variance_le_four_mul_sum_sq {K n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hbn : b ≤ n) {σb : ℝ} (hsamp : SamplingSecondMoment E n b σb)
    (f : Fin n → E → ℝ) (h : E → EReal) (ψ : E → ℝ) (x₀ : E) (η₀ ηMin ηMax α θ : ℝ) (m : ℕ)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ω ≤
      (4 * σb / ((b : ℝ) * n)) *
        ∑ i : Fin n,
          ‖fderiv ℝ (f i) (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            fderiv ℝ (f i) ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).phi i)‖ ^ 2 := by
  have hpref : ∀ ω₁ ω₂ : BatchSeq K n b, (∀ j : Fin K, j.val ≤ k.val → ω₁ j = ω₂ j) →
      ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₁ k.val).x‖ ^ 2 =
      ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω₂ k.val).x‖ ^ 2 := by
    intro ω₁ ω₂ hp
    rw [adaBpsgGradEstRun_le_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m hp,
      adaBpsgRun_prefix hbn f h ψ x₀ η₀ ηMin ηMax α θ m fun j hj ↦ hp j hj.le]
  rw [condExp_batchSeqMeasure_apply hbn k hpref ω]
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  let a : Fin n → StrongDual ℝ E := fun i ↦ fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)
  let aBar : StrongDual ℝ E := (n : ℝ)⁻¹ • ∑ i : Fin n, a i
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum_id : aBar + st.mu = finiteSumGrad f st.x := by
    rw [adaBpsgRun_mu_eq_avg_gradTable, finiteSumGrad_def]
    change aBar + (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) (st.phi i) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, fderiv ℝ (f i) st.x
    simp only [aBar, a, Finset.sum_sub_distrib, smul_sub, sub_add_cancel]
  have hbatch_eq : ∀ B : BatchIdx n b,
      adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k -
        finiteSumGrad f
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m (Function.update ω k B) k.val).x =
      (b : ℝ)⁻¹ • ∑ i ∈ B.val, (a i - aBar) := by
    intro B
    rw [adaBpsgGradEstRun_def, Function.update_self, adaBpsgRun_update_lt, adaBpsgGradEst_def,
      ← hsum_id]
    have hgt : ∀ i : Fin n, st.gradTable i = fderiv ℝ (f i) (st.phi i) :=
      adaBpsgRun_gradTable_eq_fderiv hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
    have hsumB : ∑ i ∈ B.val, (fderiv ℝ (f i) st.x - st.gradTable i) =
        ∑ i ∈ B.val, a i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hgt i]
    have haBar_B : (b : ℝ)⁻¹ • ∑ _i ∈ B.val, aBar = aBar := by
      rw [Finset.sum_const, B.card_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hbpos.ne', one_smul]
    rw [hsumB]
    have hrhs : (b : ℝ)⁻¹ • ∑ i ∈ B.val, (a i - aBar) =
        (b : ℝ)⁻¹ • ∑ i ∈ B.val, a i - aBar := by
      rw [Finset.sum_sub_distrib, smul_sub, haBar_B]
    rw [hrhs]
    abel
  simp_rw [hbatch_eq, smul_eq_mul]
  have h1 := hsamp.2 a
  dsimp only at h1
  have h2 := sum_sub_avg_norm_sq_le hn a
  have hcoef_nn : 0 ≤ σb / ((b : ℝ) * n) :=
    div_nonneg ((le_trans zero_le_one hsamp.1)) (mul_nonneg hbpos.le hnpos.le)
  calc ((Fintype.card (BatchIdx n b) : ℝ))⁻¹ *
        ∑ B : BatchIdx n b, ‖(b : ℝ)⁻¹ • ∑ i ∈ B.val, (a i - aBar)‖ ^ 2
      ≤ (σb / ((b : ℝ) * n)) * ∑ i : Fin n, ‖a i - aBar‖ ^ 2 := h1
    _ ≤ (σb / ((b : ℝ) * n)) * (4 * ∑ i : Fin n, ‖a i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hcoef_nn
    _ = (4 * σb / ((b : ℝ) * n)) * ∑ i : Fin n, ‖a i‖ ^ 2 := by ring

/-- **Lemma `VB` (Convex SAGA variance bound, pointwise)** (`sections/03_theory.tex:110-126`,
`sections/10_appendix.tex:125-182`): under Assumption 1 (common + convex),
`𝔼_k[‖∇̃_k - ∇f(x_k)‖_*^2](ω) ≤ (16 σ_b M / b) * (Δ(x_k) + n⁻¹ ∑_i Δ_i(φ_i^k))`. -/
theorem convex_saga_variance_bound_apply {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ω ≤
      (16 * σb * M / b) *
        (avgLinGap f xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x +
          (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar
            ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).phi i)) := by
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hmem := hcom.hrun_mem_D ω k.val k.isLt.le
  have hvar := saga_variance_le_four_mul_sum_sq hcom.hn hcom.hb hbn hcom.hsampling
    f h ψ x₀ η₀ ηMin ηMax α θ m k ω
  have hcomp : ∀ i : Fin n,
      ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 ≤
        4 * M * (componentLinGap f i xStar st.x + componentLinGap f i xStar (st.phi i)) := by
    intro i
    have hsplit : fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i) =
        (fderiv ℝ (f i) st.x - fderiv ℝ (f i) xStar) -
          (fderiv ℝ (f i) (st.phi i) - fderiv ℝ (f i) xStar) := by abel
    have htri : ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ≤
        ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) xStar‖ +
          ‖fderiv ℝ (f i) (st.phi i) - fderiv ℝ (f i) xStar‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    have hsq1 : ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 ≤
        2 * ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) xStar‖ ^ 2 +
          2 * ‖fderiv ℝ (f i) (st.phi i) - fderiv ℝ (f i) xStar‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hquad : 0 ≤ (‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) xStar‖ -
          ‖fderiv ℝ (f i) (st.phi i) - fderiv ℝ (f i) xStar‖) ^ 2 := sq_nonneg _
      linarith
    have hsb1 : ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) xStar‖ ^ 2 ≤
        2 * M * componentLinGap f i xStar st.x := by
      simpa [componentLinGap_def] using hcv.hf_self_bound i st.x hmem.1 xStar hcv.hxStar_mem_D
    have hsb2 : ‖fderiv ℝ (f i) (st.phi i) - fderiv ℝ (f i) xStar‖ ^ 2 ≤
        2 * M * componentLinGap f i xStar (st.phi i) := by
      simpa [componentLinGap_def] using
        hcv.hf_self_bound i (st.phi i) (hmem.2 i) xStar hcv.hxStar_mem_D
    linarith
  have hsum : ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 ≤
      4 * M * (∑ i : Fin n, componentLinGap f i xStar st.x +
        ∑ i : Fin n, componentLinGap f i xStar (st.phi i)) := by
    calc ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2
        ≤ ∑ i : Fin n, 4 * M *
            (componentLinGap f i xStar st.x + componentLinGap f i xStar (st.phi i)) :=
          Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = 4 * M * (∑ i : Fin n, componentLinGap f i xStar st.x +
            ∑ i : Fin n, componentLinGap f i xStar (st.phi i)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hcom.hn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hcom.hb
  have hcoef_nn : 0 ≤ 4 * σb / ((b : ℝ) * n) :=
    div_nonneg (by linarith [hcom.hσb]) (mul_nonneg hbpos.le hnpos.le)
  calc (batchSeqMeasure K n b)[
        fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ω
      ≤ (4 * σb / ((b : ℝ) * n)) *
          ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 := hvar
    _ ≤ (4 * σb / ((b : ℝ) * n)) *
          (4 * M * (∑ i : Fin n, componentLinGap f i xStar st.x +
            ∑ i : Fin n, componentLinGap f i xStar (st.phi i))) :=
        mul_le_mul_of_nonneg_left hsum hcoef_nn
    _ = (16 * σb * M / b) *
          (avgLinGap f xStar st.x +
            (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar (st.phi i)) := by
        rw [avgLinGap_eq_avg_componentLinGap]
        field_simp [hnpos.ne', hbpos.ne']
        ring

/-- **Lemma `VB` (Convex SAGA variance bound, `a.e.` form)** (`sections/03_theory.tex:110-126`). -/
theorem convex_saga_variance_bound {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ} {xStar : E}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (hcv : IsAdaBpsgConvex D f h M xStar) (k : Fin K) :
    (batchSeqMeasure K n b)[
        fun ω ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k -
          fderiv ℝ (finiteSumObj f)
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ≤ᵐ[batchSeqMeasure K n b]
      fun ω ↦ (16 * σb * M / b) *
        (avgLinGap f xStar (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x +
          (n : ℝ)⁻¹ * ∑ i : Fin n, componentLinGap f i xStar
            ((adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).phi i)) := by
  have heq : (fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
        fderiv ℝ (finiteSumObj f)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2) =
      fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 := by
    ext ω'
    rw [fderiv_finiteSumObj fun i ↦
      hcom.hf_diff i _ (hcom.hDX (hcom.hrun_mem_D ω' k.val k.isLt.le).1)]
  rw [heq]
  exact Filter.Eventually.of_forall fun ω ↦ convex_saga_variance_bound_apply hcom hcv k ω

/-- **Lemma `nonconvexVariance` (Nonconvex SAGA variance bound, pointwise)**
(`sections/03_theory.tex:208-218`, `sections/10_appendix.tex:304-325`): under Items 1–5 of
Assumption 1,
`𝔼_k[‖∇̃_k - ∇f(x_k)‖_*^2](ω) ≤ (4 σ_b M^2 / (b n)) ∑_i ‖x_k - φ_i^k‖^2`. -/
theorem nonconvex_saga_variance_bound_apply {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) (ω : BatchSeq K n b) :
    (batchSeqMeasure K n b)[
        fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ω ≤
      (4 * σb * M ^ 2 / ((b : ℝ) * n)) *
        ∑ i : Fin n,
          ‖(adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).phi i‖ ^ 2 := by
  set st := adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val
  have hmem := hcom.hrun_mem_D ω k.val k.isLt.le
  have hvar := saga_variance_le_four_mul_sum_sq hcom.hn hcom.hb hbn hcom.hsampling
    f h ψ x₀ η₀ ηMin ηMax α θ m k ω
  have hsum : ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 ≤
      M ^ 2 * ∑ i : Fin n, ‖st.x - st.phi i‖ ^ 2 := by
    calc ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2
        ≤ ∑ i : Fin n, (M * ‖st.x - st.phi i‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hcom.hcomp_lip i st.x hmem.1 (st.phi i) (hmem.2 i)) 2
      _ = M ^ 2 * ∑ i : Fin n, ‖st.x - st.phi i‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hcom.hn
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr hcom.hb
  have hcoef_nn : 0 ≤ 4 * σb / ((b : ℝ) * n) :=
    div_nonneg (by linarith [hcom.hσb]) (mul_nonneg hbpos.le hnpos.le)
  calc (batchSeqMeasure K n b)[
        fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
          finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ω
      ≤ (4 * σb / ((b : ℝ) * n)) *
          ∑ i : Fin n, ‖fderiv ℝ (f i) st.x - fderiv ℝ (f i) (st.phi i)‖ ^ 2 := hvar
    _ ≤ (4 * σb / ((b : ℝ) * n)) * (M ^ 2 * ∑ i : Fin n, ‖st.x - st.phi i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hcoef_nn
    _ = (4 * σb * M ^ 2 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖st.x - st.phi i‖ ^ 2 := by ring

/-- **Lemma `nonconvexVariance` (Nonconvex SAGA variance bound, `a.e.` form)**
(`sections/03_theory.tex:208-218`). -/
theorem nonconvex_saga_variance_bound {K n b : ℕ} {hbn : b ≤ n} {X D Ωsc Ωdiff : Set E}
    {f : Fin n → E → ℝ} {h : E → EReal} {ψ : E → ℝ} {x₀ : E}
    {η₀ ηMin ηMax α θ Lbar Lubar M σb : ℝ} {m : ℕ}
    (hcom : IsAdaBpsgCommon K n b hbn X D Ωsc Ωdiff f h ψ x₀ η₀ ηMin ηMax α θ Lbar Lubar M σb m)
    (k : Fin K) :
    (batchSeqMeasure K n b)[
        fun ω ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k -
          fderiv ℝ (finiteSumObj f)
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x‖ ^ 2 |
        batchFiltration K n b k.val] ≤ᵐ[batchSeqMeasure K n b]
      fun ω ↦ (4 * σb * M ^ 2 / ((b : ℝ) * n)) *
        ∑ i : Fin n,
          ‖(adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).x -
            (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω k.val).phi i‖ ^ 2 := by
  have heq : (fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
        fderiv ℝ (finiteSumObj f)
          (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2) =
      fun ω' ↦ ‖adaBpsgGradEstRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k -
        finiteSumGrad f (adaBpsgRun hbn f h ψ x₀ η₀ ηMin ηMax α θ m ω' k.val).x‖ ^ 2 := by
    ext ω'
    rw [fderiv_finiteSumObj fun i ↦
      hcom.hf_diff i _ (hcom.hDX (hcom.hrun_mem_D ω' k.val k.isLt.le).1)]
  rw [heq]
  exact Filter.Eventually.of_forall fun ω ↦ nonconvex_saga_variance_bound_apply hcom k ω

end VarianceBounds

end Papers.arxiv_2608_12009
