module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Santacreu, Pablo Sevilla-Peris,
   "Transference of ergodic properties of operators via matrix actions", arXiv:2605.25684,
   https://arxiv.org/abs/2605.25684v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25684.Weighted

import PaperLib.Analysis.LocallyConvex.Reflexive
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Power-Weighted and Exponential Summability Equivalences

This module formalizes the main theorems of Section 5 of Daniel Santacreu and Pablo Sevilla-Peris,
*"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`).

## Main declarations

* **Power and exponential comparisons (`Proposition bartleby`, `Proposition cuidate`)**:
  `pairPropC_idMatrix_powerMatrix`, `not_pairPropC_powerMatrix_idMatrix`,
  `pairProp2C_idMatrix_expMatrix`, `pairProp2C_expMatrix_idMatrix`,
  `isOpMatrixBounded_powerMatrix_of_powerBounded`,
  `isOpMatrixBounded_iff_isOpMatrixBounded_expMatrix`,
  `isOpMatrixErgodic_idMatrix_iff_expMatrix`.
* **Cesàro boundedness across power weights (`Proposition musgania`, border remark,
  `Theorem nana`)**:
  `pairPropC_powerMatrix`, `not_pairPropC_powerMatrix_of_le_neg_one`,
  `isOpMatrixBounded_cesaroMatrix_tfae`.
* **Mean ergodicity across power weights (`Proposition cordero`, `Theorem matermea`)**:
  `pairProp2C_powerMatrix`, `isOpMatrixErgodic_cesaroMatrix_tfae`.

## Source correspondence

* **Section 5** (*Variants of classical notions*, `SantacreuSevilla_final.tex` lines 825–1021):
  - Proposition `bartleby`: `pairPropC_idMatrix_powerMatrix`, `not_pairPropC_powerMatrix_idMatrix`,
    `pairProp2C_idMatrix_expMatrix`, `pairProp2C_expMatrix_idMatrix`.
  - Power-boundedness proposition & Proposition `cuidate`:
    `isOpMatrixBounded_powerMatrix_of_powerBounded`,
    `isOpMatrixBounded_iff_isOpMatrixBounded_expMatrix`,
    `isOpMatrixErgodic_idMatrix_iff_expMatrix`.
  - Proposition `musgania`, border remark, and Theorem `nana`:
    `pairPropC_powerMatrix`, `not_pairPropC_powerMatrix_of_le_neg_one`,
    `isOpMatrixBounded_cesaroMatrix_tfae`.
  - Proposition `cordero` and Theorem `matermea`:
    `pairProp2C_powerMatrix`, `isOpMatrixErgodic_cesaroMatrix_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2605_25684

section SectionFiveResults

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma rclike_polynormableSpace_local {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  infer_instance

private lemma pairPropC_of_isProbabilityMatrix {B : ℕ → ℕ → 𝕜} (hB : IsProbabilityMatrix B) :
    PairPropC (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) B := by
  refine ⟨B, hB.lowerTriangular, hB.lowerTriangular.triMatrixMul_id_right, ?_⟩
  refine (hasRowSumBounded_iff_of_isLowerTriangular hB.lowerTriangular).2 ⟨1, fun n ↦ ?_⟩
  exact (hB.sum_norm_eq_one n).le

/-- **Proposition `bartleby` (i)**: `(Id, M_p)` satisfies `(*C)` for every `p : ℝ`. -/
theorem pairPropC_idMatrix_powerMatrix (p : ℝ) :
    PairPropC (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) (powerMatrix p) :=
  pairPropC_of_isProbabilityMatrix (isProbabilityMatrix_powerMatrix p)

/-- **Proposition `bartleby` (ii)**: `(M_p, Id)` does NOT satisfy `(*C)` for any `p : ℝ`. -/
theorem not_pairPropC_powerMatrix_idMatrix (p : ℝ) :
    ¬ PairPropC (powerMatrix (𝕜 := 𝕜) p) SequenceSpace.idMatrix := by
  intro hPair
  have hInv : HasRowSumBounded (SequenceSpace.triMatrixInv (powerMatrix (𝕜 := 𝕜) p)) := by
    have h := (pairPropC_iff_triMatrixMul_triMatrixInv (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) p)
      (isProbabilityMatrix_idMatrix (𝕜 := 𝕜)).lowerTriangular).1 hPair
    rwa [SequenceSpace.triMatrixMul_id_left] at h
  rw [triMatrixInv_powerMatrix_eq p,
    hasRowSumBounded_iff_of_isLowerTriangular (isLowerTriangularMatrix_weightedProbInv _)] at hInv
  obtain ⟨K, hK⟩ := hInv
  have hrow : ∀ n : ℕ, 2 * (powerSum n p / (n + 2 : ℝ) ^ p) ≤ K := fun n ↦ by
    have hn := hK (n + 1)
    have hsplit : ∑ i ∈ Finset.range (n + 2),
        ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ (j + 1 : ℝ) ^ p) (n + 1) i‖ =
        powerSum n p / (n + 2 : ℝ) ^ p + powerSum (n + 1) p / (n + 2 : ℝ) ^ p := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hz : ∑ i ∈ Finset.range n,
          ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ (j + 1 : ℝ) ^ p) (n + 1) i‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hin : i < n := Finset.mem_range.1 hi
          simp [weightedProbInv_def, show i ≠ n + 1 by omega, show n ≠ i by omega]
      rw [hz, zero_add]
      have h1 : ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ (j + 1 : ℝ) ^ p) (n + 1) n‖ =
          powerSum n p / (n + 2 : ℝ) ^ p := by
        rw [weightedProbInv_def, ite_eq_right (by omega : n ≠ n + 1), ite_eq_left rfl,
          RCLike.norm_ofReal, abs_neg]
        change |powerSum n p / (((n + 1 : ℕ) : ℝ) + 1) ^ p| = _
        rw [abs_of_pos (div_pos (powerSum_pos n p) (by positivity))]
        congr 2
        push_cast
        ring
      have h2 : ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ (j + 1 : ℝ) ^ p) (n + 1) (n + 1)‖ =
          powerSum (n + 1) p / (n + 2 : ℝ) ^ p := by
        rw [weightedProbInv_def, ite_eq_left rfl, RCLike.norm_ofReal]
        change |powerSum (n + 1) p / (((n + 1 : ℕ) : ℝ) + 1) ^ p| = _
        rw [abs_of_pos (div_pos (powerSum_pos (n + 1) p) (by positivity))]
        congr 2
        push_cast
        ring
      rw [h1, h2]
    have hle : powerSum n p ≤ powerSum (n + 1) p := by
      rw [powerSum_succ]
      exact le_add_of_nonneg_right (by positivity)
    have hdiv_le : powerSum n p / (n + 2 : ℝ) ^ p ≤ powerSum (n + 1) p / (n + 2 : ℝ) ^ p :=
      div_le_div_of_nonneg_right hle (by positivity)
    linarith
  have htend : Tendsto (fun n : ℕ ↦ 2 * (powerSum n p / (n + 2 : ℝ) ^ p)) atTop atTop := by
    refine Tendsto.const_mul_atTop two_pos ?_
    rcases lt_trichotomy p (-1) with hp | rfl | hp
    · have hlow : ∀ n : ℕ, (n + 2 : ℝ) ^ (-p) ≤ powerSum n p / (n + 2 : ℝ) ^ p := fun n ↦ by
        rw [Real.rpow_neg (by positivity), ← one_div]
        exact div_le_div_of_nonneg_right (powerSum_bounds.1 p hp n).1 (by positivity)
      exact tendsto_atTop_mono hlow
        ((tendsto_rpow_atTop (by linarith)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    · have hlow : ∀ n : ℕ, (n + 2 : ℝ) * Real.log (n + 1) ≤
          powerSum n (-1) / (n + 2 : ℝ) ^ (-1 : ℝ) := fun n ↦ by
        rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm (powerSum n (-1))]
        exact mul_le_mul_of_nonneg_left (powerSum_bounds.2.1 n).1
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hlog_ge : ∀ᶠ n : ℕ in atTop, (n + 2 : ℝ) ≤ (n + 2 : ℝ) * Real.log (n + 1) := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.one_sub_inv_le_log_of_pos zero_lt_two
          norm_num at h
          exact h
        have h4 : (1 : ℝ) ≤ Real.log 4 := by
          have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4eq, Real.log_pow, Nat.cast_ofNat]
          linarith
        have hle4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ n + 1)
        exact le_mul_of_one_le_right (by positivity)
          (h4.trans (Real.log_le_log (by norm_num) hle4))
      have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact tendsto_atTop_mono hlow (tendsto_atTop_mono' atTop hlog_ge hlin)
    · have hp1 : 0 < p + 1 := by linarith
      have hlow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (p + 1) / max (p + 1) 1) * (n + 2 : ℝ) ≤
          powerSum n p / (n + 2 : ℝ) ^ p := fun n ↦ by
        have h1 : (n + 1 : ℝ) ^ (p + 1) / max (p + 1) 1 ≤ powerSum n p :=
          (powerSum_bounds.2.2 p hp n).1
        have h2 : (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]
          have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
          linarith
        have h3 : (1 / 2 : ℝ) ^ (p + 1) ≤ (n + 1 : ℝ) ^ (p + 1) / (n + 2 : ℝ) ^ (p + 1) := by
          have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hn2 : (0 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          calc (1 / 2 : ℝ) ^ (p + 1)
              ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (p + 1) :=
                  Real.rpow_le_rpow (by positivity) h2 hp1.le
            _ = (n + 1 : ℝ) ^ (p + 1) / (n + 2 : ℝ) ^ (p + 1) :=
                  Real.div_rpow hn1 hn2 (p + 1)
        calc ((1 / 2 : ℝ) ^ (p + 1) / max (p + 1) 1) * (n + 2 : ℝ)
            ≤ (((n + 1 : ℝ) ^ (p + 1) / (n + 2 : ℝ) ^ (p + 1)) / max (p + 1) 1) *
                (n + 2 : ℝ) := by
                  refine mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
          _ = ((n + 1 : ℝ) ^ (p + 1) / max (p + 1) 1) / (n + 2 : ℝ) ^ p := by
                have hp_eq : (n + 2 : ℝ) ^ (p + 1) = (n + 2 : ℝ) ^ p * (n + 2 : ℝ) :=
                  Real.rpow_add_one (by positivity) p
                rw [hp_eq]
                field_simp [(by positivity : (n + 2 : ℝ) ^ p ≠ 0)]
          _ ≤ powerSum n p / (n + 2 : ℝ) ^ p :=
                div_le_div_of_nonneg_right h1 (by positivity)
      exact tendsto_atTop_mono hlow
        ((tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 htend (K + 1))
  linarith [hrow N, hN N le_rfl]

/-- **Proposition `bartleby` (iii)**: `(Id, M_exp)` satisfies `(*2C)`. -/
theorem pairProp2C_idMatrix_expMatrix :
    PairProp2C (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) expMatrix := by
  refine ⟨expMatrix, (isProbabilityMatrix_expMatrix (𝕜 := 𝕜)).lowerTriangular,
    (isProbabilityMatrix_expMatrix (𝕜 := 𝕜)).lowerTriangular.triMatrixMul_id_right,
    (hasRowSumBounded_iff_of_isLowerTriangular
      (isProbabilityMatrix_expMatrix (𝕜 := 𝕜)).lowerTriangular).2
      ⟨1, fun n ↦ ((isProbabilityMatrix_expMatrix (𝕜 := 𝕜)).sum_norm_eq_one n).le⟩,
    ?_⟩
  rw [hasColTendstoZero_def]
  intro k
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(expMatrix (𝕜 := 𝕜) n k : 𝕜)‖ ≤
      Real.exp (k + 1) * (expSum n)⁻¹ := by
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [expMatrix_def, ite_eq_left hn, RCLike.norm_ofReal,
      abs_of_pos (div_pos (expWeight_pos k) (expSum_pos n)), div_eq_mul_inv]
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (k + 1) * (expSum n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_inv_expSum.const_mul (Real.exp (k + 1))
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

/-- **Proposition `bartleby` (iv)**: `(M_exp, Id)` satisfies `(*2C)`. -/
theorem pairProp2C_expMatrix_idMatrix :
    PairProp2C (expMatrix : ℕ → ℕ → 𝕜) SequenceSpace.idMatrix := by
  rw [pairProp2C_iff_triMatrixMul_triMatrixInv (isTriangleMatrix_expMatrix (𝕜 := 𝕜))
    (isProbabilityMatrix_idMatrix (𝕜 := 𝕜)).lowerTriangular,
    SequenceSpace.triMatrixMul_id_left,
    triMatrixInv_expMatrix_eq]
  refine ⟨(hasRowSumBounded_iff_of_isLowerTriangular
    (isLowerTriangularMatrix_weightedProbInv _)).2 ⟨Real.exp 1 / (Real.exp 1 - 1) + Real.exp 1,
    fun n ↦ ?_⟩, ?_⟩
  · have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    rcases n with _ | m
    · rw [Finset.sum_range_one]
      have h00 : ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ Real.exp (j + 1)) 0 0‖ = 1 := by
        simp [weightedProbInv_def]
      rw [h00]
      have h1 : 1 ≤ Real.exp 1 / (Real.exp 1 - 1) :=
        (one_le_div (sub_pos.2 he1)).2 (by linarith)
      linarith [Real.exp_pos 1]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hz : ∑ i ∈ Finset.range m,
          ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ Real.exp (j + 1)) (m + 1) i‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have him : i < m := Finset.mem_range.1 hi
          simp [weightedProbInv_def, show i ≠ m + 1 by omega, show m ≠ i by omega]
      rw [hz, zero_add]
      have h1 : ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ Real.exp (j + 1)) (m + 1) m‖ =
          expSum m / Real.exp (m + 2) := by
        rw [weightedProbInv_def, ite_eq_right (by omega : m ≠ m + 1), ite_eq_left rfl,
          RCLike.norm_ofReal, abs_neg]
        change |expSum m / Real.exp (((m + 1 : ℕ) : ℝ) + 1)| = _
        rw [abs_of_pos (div_pos (expSum_pos m) (Real.exp_pos _))]
        congr 2
        push_cast
        ring
      have h2 : ‖weightedProbInv (𝕜 := 𝕜) (fun j ↦ Real.exp (j + 1)) (m + 1) (m + 1)‖ =
          expSum (m + 1) / Real.exp (m + 2) := by
        rw [weightedProbInv_def, ite_eq_left rfl, RCLike.norm_ofReal]
        change |expSum (m + 1) / Real.exp (((m + 1 : ℕ) : ℝ) + 1)| = _
        rw [abs_of_pos (div_pos (expSum_pos (m + 1)) (Real.exp_pos _))]
        congr 2
        push_cast
        ring
      rw [h1, h2]
      have hb1 : expSum m / Real.exp (m + 2) ≤ Real.exp 1 / (Real.exp 1 - 1) := by
        have hlt := expSum_lt m
        have hexp2 : Real.exp (m + 2) = Real.exp 1 * Real.exp (m + 1) := by
          rw [← Real.exp_add]; ring_nf
        rw [div_le_iff₀ (Real.exp_pos _), hexp2]
        have hle : Real.exp (m + 1) ≤ Real.exp 1 * Real.exp (m + 1) :=
          le_mul_of_one_le_left (Real.exp_pos _).le he1.le
        calc expSum m ≤ (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp (m + 1) := hlt.le
          _ ≤ (Real.exp 1 / (Real.exp 1 - 1)) * (Real.exp 1 * Real.exp (m + 1)) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg (Real.exp_pos 1).le (sub_pos.2 he1).le)
      have hb2 : expSum (m + 1) / Real.exp (m + 2) ≤ Real.exp 1 := by
        have hlt := expSum_lt (m + 1)
        have hm_eq : Real.exp (((m + 1 : ℕ) : ℝ) + 1) = Real.exp ((m : ℝ) + 2) := by
          congr 1; push_cast; ring
        rw [hm_eq] at hlt
        rw [div_le_iff₀ (Real.exp_pos _)]
        calc expSum (m + 1) ≤ (Real.exp 1 / (Real.exp 1 - 1)) * Real.exp (m + 2) := hlt.le
          _ ≤ Real.exp 1 * Real.exp (m + 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              rw [div_le_iff₀ (sub_pos.2 he1)]
              have h2 : (2 : ℝ) ≤ Real.exp 1 := by
                linarith [Real.add_one_le_exp (1 : ℝ)]
              nlinarith [Real.exp_pos 1]
      linarith
  · rw [hasColTendstoZero_def]
    intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 2) fun n hn ↦ ?_
    simp [weightedProbInv_def, show k ≠ n by omega, show n ≠ k + 1 by omega]

/-- Every power-bounded operator on a locally convex space is `M_p`-bounded for every `p : ℝ`. -/
theorem isOpMatrixBounded_powerMatrix_of_powerBounded {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {T : E →L[𝕜] E} (hT : IsOpMatrixBounded (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T) (p : ℝ) :
    IsOpMatrixBounded (powerMatrix (𝕜 := 𝕜) p) T :=
  schubert_op_bounded (isProbabilityMatrix_idMatrix (𝕜 := 𝕜)).lowerTriangular
    (pairPropC_idMatrix_powerMatrix p) hT

/-- On a locally convex space, an operator is power-bounded iff it is `M_exp`-bounded. -/
theorem isOpMatrixBounded_iff_isOpMatrixBounded_expMatrix {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    (T : E →L[𝕜] E) :
    IsOpMatrixBounded (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T ↔
      IsOpMatrixBounded (expMatrix (𝕜 := 𝕜)) T :=
  ⟨fun h ↦ schubert_op_bounded (isProbabilityMatrix_idMatrix (𝕜 := 𝕜)).lowerTriangular
      (pairProp2C_idMatrix_expMatrix (𝕜 := 𝕜)).toPairPropC h,
    fun h ↦ schubert_op_bounded (isProbabilityMatrix_expMatrix (𝕜 := 𝕜)).lowerTriangular
      (pairProp2C_expMatrix_idMatrix (𝕜 := 𝕜)).toPairPropC h⟩

/-- **Proposition `cuidate`**: on a reflexive locally convex space, `T^n` converges pointwise iff
`T` is `Id`-ergodic iff `T` is `M_exp`-ergodic. -/
theorem isOpMatrixErgodic_idMatrix_iff_expMatrix {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
    (T : E →L[𝕜] E) :
    List.TFAE
      [ ∃ P : E →L[𝕜] E, ∀ x : E, Tendsto (fun n ↦ (T ^ n) x) atTop (𝓝 (P x)),
        IsOpMatrixErgodic (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T,
        IsOpMatrixErgodic (expMatrix (𝕜 := 𝕜)) T ] := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local (𝕜 := 𝕜) (E := E)
  have : BarrelledSpace 𝕜 E := ReflexiveSpace.barrelledSpace
  tfae_have 1 ↔ 2 := (isOpMatrixErgodic_idMatrix_iff T).symm
  tfae_have 2 → 3 := by
    intro hId
    have hBdd : IsOpMatrixBounded (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T :=
      ((isOpMatrixErgodic_iff _ T).1 hId).isMatrixBounded
    have hSt : ∀ x : E, IsMatrixStable (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T x := by
      intro x
      obtain ⟨P, hP⟩ := (isOpMatrixErgodic_idMatrix_iff T).1 hId
      have hshift : Tendsto (fun n ↦ (T ^ (n + 1)) x) atTop (𝓝 (P x)) :=
        (tendsto_add_atTop_iff_nat 1).2 (hP x)
      have h1 : Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E) ((T ^ n) x)) atTop (𝓝 0) := by
        have hsub := hshift.sub (hP x)
        rw [sub_self] at hsub
        refine hsub.congr fun n ↦ ?_
        simp only [sub_apply, ContinuousLinearMap.id_apply, pow_succ']
        rfl
      refine (isMatrixStable_iff _ T x).2 ⟨?_, ?_⟩
      · simpa only [matrixOpSeq_idMatrix] using h1
      · refine h1.congr fun n ↦ ?_
        have hcomm := matrixOpSeq_comm_sub_id_apply (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) T n x
        simpa only [matrixOpSeq_idMatrix] using hcomm
    exact isOpMatrixErgodic_of_isMatrixStable_of_reflexive isProbabilityMatrix_idMatrix
      isProbabilityMatrix_expMatrix pairProp2C_idMatrix_expMatrix hBdd hSt
  tfae_have 3 → 2 := by
    intro hExp
    have hBdd : IsOpMatrixBounded (expMatrix (𝕜 := 𝕜)) T :=
      ((isOpMatrixErgodic_iff _ T).1 hExp).isMatrixBounded
    obtain ⟨P, hP⟩ := (isOpMatrixErgodic_iff (expMatrix (𝕜 := 𝕜)) T).1 hExp
    have hSt : ∀ x : E, IsMatrixStable (expMatrix (𝕜 := 𝕜)) T x := by
      intro x
      set L := matrixOpSeq (expMatrix (𝕜 := 𝕜)) (fun k ↦ T ^ k)
      have hdiff : Tendsto (fun n ↦ L (n + 1) x - L n x) atTop (𝓝 0) := by
        have hshift : Tendsto (fun n ↦ L (n + 1) x) atTop (𝓝 (P x)) :=
          (tendsto_add_atTop_iff_nat 1).2 (hP x)
        simpa only [sub_self] using hshift.sub (hP x)
      have hL1 : ∀ n : ℕ, L (n + 1) x =
          ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜) • x +
            (1 - ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜)) • T (L n x) := by
        intro n
        have hexp_pos : (0 : ℝ) < expSum n := expSum_pos n
        have hT_sum : T (L n x) =
            ∑ k ∈ Finset.range (n + 1),
              ((Real.exp (k + 1) / expSum n : ℝ) : 𝕜) • (T ^ (k + 1)) x := by
          rw [matrixOpSeq_apply, map_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          have hpow1 : T ((T ^ k) x) = (T ^ (k + 1)) x := by rw [pow_succ']; rfl
          rw [map_smul, expMatrix_def, ite_eq_left hkn, hpow1]
        rw [matrixOpSeq_apply, Finset.sum_range_succ']
        have h0 : expMatrix (𝕜 := 𝕜) (n + 1) 0 • (T ^ 0) x =
            ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜) • x := by
          rw [expMatrix_def, ite_eq_left (Nat.zero_le _), pow_zero, one_apply_eq_self]
          congr 2
          simp
        have hrest : ∑ k ∈ Finset.range (n + 1),
            expMatrix (𝕜 := 𝕜) (n + 1) (k + 1) • (T ^ (k + 1)) x =
            (1 - ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜)) • T (L n x) := by
          rw [hT_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          rw [expMatrix_def, ite_eq_left (Nat.succ_le_succ hkn), smul_smul]
          congr 2
          rw [← RCLike.ofReal_one (K := 𝕜), ← RCLike.ofReal_sub (1 : ℝ), ← RCLike.ofReal_mul]
          congr 1
          have hsucc := expSum_succ_eq n
          have hexp_add : Real.exp (((k + 1 : ℕ) : ℝ) + 1) =
              Real.exp 1 * Real.exp ((k : ℝ) + 1) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          rw [hexp_add, hsucc]
          have hden : Real.exp 1 + Real.exp 1 * expSum n ≠ 0 := by positivity
          field_simp [hexp_pos.ne', hden]
          ring
        rw [h0, hrest, add_comm]
      have hrec : ∀ n : ℕ, (L (n + 1) x - L n x) +
          ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜) • (T (L n x) - x) =
          (T - ContinuousLinearMap.id 𝕜 E) (L n x) := fun n ↦ by
        rw [hL1 n, sub_apply, ContinuousLinearMap.id_apply]
        module
      have hterm2 : Tendsto (fun n : ℕ ↦
          ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜) • (T (L n x) - x)) atTop (𝓝 0) := by
        have hinv_c : Tendsto (fun n : ℕ ↦ ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜))
            atTop (𝓝 0) := by
          have h := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
          rw [RCLike.ofReal_zero] at h
          have hr : Tendsto (fun n : ℕ ↦ Real.exp 1 / expSum (n + 1)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
              (tendsto_inv_expSum.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp 1)
          exact h.comp hr
        have hTL : Tendsto (fun n : ℕ ↦ T (L n x) - x) atTop (𝓝 (T (P x) - x)) :=
          ((T.continuous.tendsto (P x)).comp (hP x)).sub tendsto_const_nhds
        simpa only [zero_smul] using hinv_c.smul hTL
      have hsum_tend : Tendsto (fun n : ℕ ↦ (L (n + 1) x - L n x) +
          ((Real.exp 1 / expSum (n + 1) : ℝ) : 𝕜) • (T (L n x) - x)) atTop (𝓝 0) := by
        simpa only [add_zero] using hdiff.add hterm2
      have h1 : Tendsto (fun n ↦ (T - ContinuousLinearMap.id 𝕜 E) (L n x)) atTop (𝓝 0) :=
        hsum_tend.congr hrec
      have h2 : Tendsto (fun n ↦ matrixOpSeq (expMatrix (𝕜 := 𝕜)) (fun k ↦ T ^ k) n
          ((T - ContinuousLinearMap.id 𝕜 E) x)) atTop (𝓝 0) :=
        h1.congr fun n ↦ by
          dsimp only [L]
          exact matrixOpSeq_comm_sub_id_apply (expMatrix (𝕜 := 𝕜)) T n x
      exact (isMatrixStable_iff _ T x).2 ⟨h1, h2⟩
    exact isOpMatrixErgodic_of_isMatrixStable_of_reflexive isProbabilityMatrix_expMatrix
      isProbabilityMatrix_idMatrix pairProp2C_expMatrix_idMatrix hBdd hSt
  tfae_finish

private lemma powerSum_tel (p q : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n,
      powerSum i p * (((i : ℝ) + 2) ^ (q - p) - ((i : ℝ) + 1) ^ (q - p)) =
      powerSum n p * ((n : ℝ) + 1) ^ (q - p) - powerSum n q := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_eq : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 2) := by push_cast; ring
    rw [Finset.sum_range_succ, ih, powerSum_succ m p, powerSum_succ m q, hm_eq]
    have hpow : ((m : ℝ) + 2) ^ p * ((m : ℝ) + 2) ^ (q - p) = ((m : ℝ) + 2) ^ q := by
      rw [← Real.rpow_add (by positivity), add_sub_cancel]
    linear_combination -hpow

private lemma triMatrixMul_powerMatrix_inv_sum_norm {p q : ℝ} (hpq : p < q) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      ‖SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
        (SequenceSpace.triMatrixInv (powerMatrix p)) n i‖ =
      2 * (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) - 1 := by
  have hentry := triMatrixMul_weightedProbMatrix_inv (𝕜 := 𝕜)
    (powerWeight_pos q) (powerWeight_pos p) n
  have hsum_real : ∑ i ∈ Finset.range (n + 1),
      ‖SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
        (SequenceSpace.triMatrixInv (powerMatrix p)) n i‖ =
      (∑ i ∈ Finset.range n,
        powerSum i p * (((i : ℝ) + 2) ^ (q - p) - ((i : ℝ) + 1) ^ (q - p))) / powerSum n q +
        (powerSum n p / powerSum n q) * (n + 1 : ℝ) ^ (q - p) := by
    rw [Finset.sum_range_succ, Finset.sum_div]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) ?_
    · have hin : i < n := Finset.mem_range.1 hi
      change ‖SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) fun k ↦ (k + 1 : ℝ) ^ q)
          (SequenceSpace.triMatrixInv (weightedProbMatrix fun k ↦ (k + 1 : ℝ) ^ p)) n i‖ = _
      rw [hentry i, ite_eq_left hin, RCLike.norm_ofReal]
      change |(powerSum i p / powerSum n q) *
          (((i : ℝ) + 1) ^ q / ((i : ℝ) + 1) ^ p -
            (((i + 1 : ℕ) : ℝ) + 1) ^ q / (((i + 1 : ℕ) : ℝ) + 1) ^ p)| = _
      rw [← Real.rpow_sub (by positivity), ← Real.rpow_sub (by positivity), Nat.cast_add,
        Nat.cast_one, add_assoc (i : ℝ) 1 1, show (1 : ℝ) + 1 = 2 by norm_num]
      have hle_pow : ((i : ℝ) + 1) ^ (q - p) ≤ ((i : ℝ) + 2) ^ (q - p) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.2 hpq.le)
      have hnonpos : (powerSum i p / powerSum n q) *
          (((i : ℝ) + 1) ^ (q - p) - ((i : ℝ) + 2) ^ (q - p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (powerSum_pos i p).le (powerSum_pos n q).le) (sub_nonpos.2 hle_pow)
      rw [abs_of_nonpos hnonpos]
      ring
    · change ‖SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) fun k ↦ (k + 1 : ℝ) ^ q)
          (SequenceSpace.triMatrixInv (weightedProbMatrix fun k ↦ (k + 1 : ℝ) ^ p)) n n‖ = _
      rw [hentry n, ite_eq_right (lt_irrefl n), ite_eq_left rfl, RCLike.norm_ofReal, abs_of_nonneg]
      · congr 1
        rw [← Real.rpow_sub (by positivity)]
      · exact mul_nonneg (div_nonneg (powerSum_pos n p).le (powerSum_pos n q).le)
          (div_nonneg (powerWeight_pos q n).le (powerWeight_pos p n).le)
  rw [hsum_real, powerSum_tel]
  field_simp [(powerSum_pos n q).ne']
  ring

/-- **Proposition `musgania`**: `(M_p, M_q)` satisfies `(*C)` whenever `q ≤ p` or `-1 < p < q`. -/
theorem pairPropC_powerMatrix {p q : ℝ} (hpq : q ≤ p ∨ (-1 < p ∧ p < q)) :
    PairPropC (powerMatrix (𝕜 := 𝕜) p) (powerMatrix q) := by
  have hAtri := isTriangleMatrix_powerMatrix (𝕜 := 𝕜) p
  have hBtri := ((SequenceSpace.isTriangleMatrix_def _).1
    (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) q)).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hAtri.triMatrixInv_isTriangleMatrix).1
  rw [pairPropC_iff_triMatrixMul_triMatrixInv hAtri hBtri]
  have hCTri : SequenceSpace.IsLowerTriangularMatrix
      (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
        (SequenceSpace.triMatrixInv (powerMatrix p))) :=
    hInvTri.triMatrixMul (powerMatrix q)
  rw [hasRowSumBounded_iff_of_isLowerTriangular hCTri]
  rcases hpq with hqp | ⟨hp_gt, hp_lt⟩
  · refine ⟨1, fun n ↦ ?_⟩
    have hsum1 : ∑ i ∈ Finset.range (n + 1),
        SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
          (SequenceSpace.triMatrixInv (powerMatrix p)) n i = 1 := by
      have hmul : SequenceSpace.triMatrixMul
          (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
            (SequenceSpace.triMatrixInv (powerMatrix p)))
          (powerMatrix p) = powerMatrix q := by
        rw [SequenceSpace.triMatrixMul_assoc hInvTri, hAtri.triMatrixMul_triMatrixInv_left,
          hBtri.triMatrixMul_id_right]
      have hC_row : ∀ m, ∑ i ∈ Finset.range (m + 1),
          SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
            (SequenceSpace.triMatrixInv (powerMatrix p)) m i = 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m _ =>
          have hq_sum := (isProbabilityMatrix_powerMatrix (𝕜 := 𝕜) q).row_sum_one m
          have hstep : ∀ k ≤ m,
              (powerMatrix (𝕜 := 𝕜) q m k : 𝕜) =
                ∑ j ∈ Finset.range (m + 1),
                  SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
                    (SequenceSpace.triMatrixInv (powerMatrix p)) m j *
                    powerMatrix p j k := fun k _ ↦ by
            rw [← SequenceSpace.triMatrixMul_apply, hmul]
          have hswap : ∑ k ∈ Finset.range (m + 1), (powerMatrix (𝕜 := 𝕜) q m k : 𝕜) =
              ∑ j ∈ Finset.range (m + 1),
                SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
                  (SequenceSpace.triMatrixInv (powerMatrix p)) m j *
                  ∑ k ∈ Finset.range (m + 1), (powerMatrix (𝕜 := 𝕜) p j k : 𝕜) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact hstep k (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
          have hrow_p : ∀ j ≤ m,
              ∑ k ∈ Finset.range (m + 1), (powerMatrix (𝕜 := 𝕜) p j k : 𝕜) = 1 := fun j hj ↦ by
            rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hj)]
            have hz : ∑ k ∈ Finset.Ico (j + 1) (m + 1), (powerMatrix (𝕜 := 𝕜) p j k : 𝕜) = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hjk : j < k := (Finset.mem_Ico.1 hk).1
                simp [powerMatrix_def, not_le.2 hjk]
            rw [hz, add_zero, (isProbabilityMatrix_powerMatrix (𝕜 := 𝕜) p).row_sum_one j]
          have hcongr : ∑ j ∈ Finset.range (m + 1),
              SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
                (SequenceSpace.triMatrixInv (powerMatrix p)) m j *
                ∑ k ∈ Finset.range (m + 1), (powerMatrix (𝕜 := 𝕜) p j k : 𝕜) =
              ∑ j ∈ Finset.range (m + 1),
                SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
                  (SequenceSpace.triMatrixInv (powerMatrix p)) m j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [hrow_p j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)), mul_one]
          rw [← hq_sum, hswap, hcongr]
      exact hC_row n
    have hnonneg_entry : ∀ i ≤ n, ∃ r : ℝ, 0 ≤ r ∧
        SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
          (SequenceSpace.triMatrixInv (powerMatrix p)) n i = (r : 𝕜) := by
      intro i hi
      change ∃ r : ℝ, 0 ≤ r ∧
        SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) fun k ↦ (k + 1 : ℝ) ^ q)
          (SequenceSpace.triMatrixInv (weightedProbMatrix fun k ↦ (k + 1 : ℝ) ^ p)) n i = (r : 𝕜)
      rw [triMatrixMul_weightedProbMatrix_inv (powerWeight_pos q) (powerWeight_pos p) n i]
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
        exact ⟨_, mul_nonneg (div_nonneg (powerSum_pos i p).le (powerSum_pos i q).le)
          (div_nonneg (powerWeight_pos q i).le (powerWeight_pos p i).le), rfl⟩
      · rw [ite_eq_left hlt]
        refine ⟨_, mul_nonneg (div_nonneg (powerSum_pos i p).le (powerSum_pos n q).le) ?_, rfl⟩
        push_cast
        rw [← Real.rpow_sub (by positivity), ← Real.rpow_sub (by positivity)]
        exact sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
    choose r hr0 hr_eq using hnonneg_entry
    have hnorm_sum : ∑ i ∈ Finset.range (n + 1),
        ‖SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
          (SequenceSpace.triMatrixInv (powerMatrix p)) n i‖ =
        RCLike.re (∑ i ∈ Finset.range (n + 1),
          SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
            (SequenceSpace.triMatrixInv (powerMatrix p)) n i) := by
      rw [map_sum RCLike.re]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [hr_eq i hin, RCLike.norm_ofReal, RCLike.ofReal_re, abs_of_nonneg (hr0 i hin)]
    rw [hnorm_sum, hsum1, RCLike.one_re]
  · have hq_gt : -1 < q := hp_gt.trans hp_lt
    refine ⟨2 * (max (q + 1) 1 / min (p + 1) 1) + 1, fun n ↦ ?_⟩
    rw [triMatrixMul_powerMatrix_inv_sum_norm (𝕜 := 𝕜) hp_lt n]
    have hup_p : powerSum n p ≤ (n + 1 : ℝ) ^ (p + 1) / min (p + 1) 1 :=
      (powerSum_bounds.2.2 p hp_gt n).2
    have hlow_q : (n + 1 : ℝ) ^ (q + 1) / max (q + 1) 1 ≤ powerSum n q :=
      (powerSum_bounds.2.2 q hq_gt n).1
    have hp1_pos : 0 < min (p + 1) 1 := lt_min (by linarith) one_pos
    have hq1_pos : 0 < max (q + 1) 1 := lt_max_of_lt_right one_pos
    have hratio : (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) ≤
        max (q + 1) 1 / min (p + 1) 1 := by
      calc (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q)
          ≤ (n + 1 : ℝ) ^ (q - p) *
              (((n + 1 : ℝ) ^ (p + 1) / min (p + 1) 1) /
                ((n + 1 : ℝ) ^ (q + 1) / max (q + 1) 1)) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hup_p (by positivity) hlow_q) (by positivity)
        _ = (max (q + 1) 1 / min (p + 1) 1) *
              (((n + 1 : ℝ) ^ (q - p) * (n + 1 : ℝ) ^ (p + 1)) / (n + 1 : ℝ) ^ (q + 1)) := by
              field_simp
        _ = max (q + 1) 1 / min (p + 1) 1 := by
              have h1 : (n + 1 : ℝ) ^ (q - p) * (n + 1 : ℝ) ^ (p + 1) =
                  (n + 1 : ℝ) ^ (q + 1) := by
                rw [← Real.rpow_add (by positivity)]
                ring_nf
              have hne_q1 : (n + 1 : ℝ) ^ (q + 1) ≠ 0 :=
                (Real.rpow_pos_of_pos (by positivity) (q + 1)).ne'
              rw [h1, div_self hne_q1, mul_one]
    linarith

/-- Border remark to Proposition `musgania`: if `p ≤ -1` and `p < q`, `(M_p, M_q)` does NOT
satisfy `(*C)`. -/
theorem not_pairPropC_powerMatrix_of_le_neg_one {p q : ℝ} (hp : p ≤ -1) (hpq : p < q) :
    ¬ PairPropC (powerMatrix (𝕜 := 𝕜) p) (powerMatrix q) := by
  intro hPair
  have hAtri := isTriangleMatrix_powerMatrix (𝕜 := 𝕜) p
  have hBtri := ((SequenceSpace.isTriangleMatrix_def _).1
    (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) q)).1
  have hInvTri := ((SequenceSpace.isTriangleMatrix_def _).1 hAtri.triMatrixInv_isTriangleMatrix).1
  have hRow := (pairPropC_iff_triMatrixMul_triMatrixInv hAtri hBtri).1 hPair
  have hCTri : SequenceSpace.IsLowerTriangularMatrix
      (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
        (SequenceSpace.triMatrixInv (powerMatrix p))) :=
    hInvTri.triMatrixMul (powerMatrix q)
  obtain ⟨K, hK⟩ := (hasRowSumBounded_iff_of_isLowerTriangular hCTri).1 hRow
  have hbound : ∀ n : ℕ, 2 * ((n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q)) - 1 ≤ K :=
    fun n ↦ by
      have h := hK n
      rw [triMatrixMul_powerMatrix_inv_sum_norm (𝕜 := 𝕜) hpq n] at h
      linarith
  have hdiv_tend : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q))
      atTop atTop := by
    have hq_minus_p : 0 < q - p := sub_pos.2 hpq
    rcases lt_trichotomy q (-1) with hq_lt | rfl | hq_gt
    · have hp_lt : p < -1 := hpq.trans hq_lt
      have hlow : ∀ n : ℕ, ((q + 1) / q) * (n + 1 : ℝ) ^ (q - p) ≤
          (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) := fun n ↦ by
        have h1 : 1 ≤ powerSum n p := (powerSum_bounds.1 p hp_lt n).1
        have h2 : powerSum n q ≤ q / (q + 1) := (powerSum_bounds.1 q hq_lt n).2
        have hratio : (q + 1) / q ≤ powerSum n p / powerSum n q := by
          calc (q + 1) / q = 1 / (q / (q + 1)) := by rw [one_div_div]
            _ ≤ powerSum n p / powerSum n q :=
                div_le_div₀ (powerSum_pos n p).le h1 (powerSum_pos n q) h2
        calc ((q + 1) / q) * (n + 1 : ℝ) ^ (q - p)
            = (n + 1 : ℝ) ^ (q - p) * ((q + 1) / q) := mul_comm _ _
          _ ≤ (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) :=
              mul_le_mul_of_nonneg_left hratio
                (Real.rpow_nonneg (x := (n : ℝ) + 1)
                  (by linarith [Nat.cast_nonneg (α := ℝ) n]) (q - p))
      have hqq1_pos : (0 : ℝ) < (q + 1) / q := div_pos_of_neg_of_neg (by linarith) (by linarith)
      exact tendsto_atTop_mono hlow
        (((tendsto_rpow_atTop hq_minus_p).comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hqq1_pos)
    · have hp_lt : p < -1 := hpq
      set s : ℝ := (-1 - p) / 2
      have hs_pos : (0 : ℝ) < s := by simp only [s]; linarith
      have hlow : ∀ n : ℕ, (s⁻¹ + 1)⁻¹ * (n + 1 : ℝ) ^ s ≤
          (n + 1 : ℝ) ^ (-1 - p) * (powerSum n p / powerSum n (-1)) := fun n ↦ by
        have h1 : 1 ≤ powerSum n p := (powerSum_bounds.1 p hp_lt n).1
        have h2 : powerSum n (-1) ≤ Real.log (n + 1) + 1 := (powerSum_bounds.2.1 n).2
        have hlog_pow : Real.log (n + 1) ≤ s⁻¹ * (n + 1 : ℝ) ^ s := by
          have hlog_sub := Real.log_le_sub_one_of_pos
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n + 1) s)
          rw [Real.log_rpow (by positivity)] at hlog_sub
          calc Real.log (n + 1) = s⁻¹ * (s * Real.log (n + 1)) := by
                field_simp [hs_pos.ne']
            _ ≤ s⁻¹ * ((n + 1 : ℝ) ^ s - 1) :=
                mul_le_mul_of_nonneg_left hlog_sub (inv_nonneg.2 hs_pos.le)
            _ ≤ s⁻¹ * (n + 1 : ℝ) ^ s :=
                mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.2 hs_pos.le)
        have hone_le : (1 : ℝ) ≤ (n + 1 : ℝ) ^ s :=
          Real.one_le_rpow (by linarith) hs_pos.le
        have hden_le : powerSum n (-1) ≤ (s⁻¹ + 1) * (n + 1 : ℝ) ^ s := by
          linarith
        have hsplit : (n + 1 : ℝ) ^ (-1 - p) = (n + 1 : ℝ) ^ s * (n + 1 : ℝ) ^ s := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          simp only [s]
          ring
        have hratio : (s⁻¹ + 1)⁻¹ * ((n + 1 : ℝ) ^ s)⁻¹ ≤
            powerSum n p / powerSum n (-1) := by
          calc (s⁻¹ + 1)⁻¹ * ((n + 1 : ℝ) ^ s)⁻¹
              = 1 / ((s⁻¹ + 1) * (n + 1 : ℝ) ^ s) := by
                  rw [← mul_inv, one_div]
            _ ≤ powerSum n p / powerSum n (-1) :=
                div_le_div₀ (powerSum_pos n p).le h1 (powerSum_pos n (-1)) hden_le
        calc (s⁻¹ + 1)⁻¹ * (n + 1 : ℝ) ^ s
            = ((n + 1 : ℝ) ^ s * (n + 1 : ℝ) ^ s) * ((s⁻¹ + 1)⁻¹ * ((n + 1 : ℝ) ^ s)⁻¹) := by
                field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n + 1) s).ne']
          _ ≤ (n + 1 : ℝ) ^ (-1 - p) * (powerSum n p / powerSum n (-1)) := by
                rw [hsplit]
                have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                exact mul_le_mul_of_nonneg_left hratio
                  (mul_nonneg (Real.rpow_nonneg hn1_nonneg s) (Real.rpow_nonneg hn1_nonneg s))
      have hcoef_pos : (0 : ℝ) < (s⁻¹ + 1)⁻¹ := by positivity
      exact tendsto_atTop_mono hlow
        (((tendsto_rpow_atTop hs_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hcoef_pos)
    · have hq1_pos : (0 : ℝ) < min (q + 1) 1 := lt_min (by linarith) one_pos
      rcases eq_or_lt_of_le hp with rfl | hp_lt
      · have hlow : ∀ n : ℕ, min (q + 1) 1 * Real.log (n + 1) ≤
            (n + 1 : ℝ) ^ (q - (-1 : ℝ)) * (powerSum n (-1) / powerSum n q) := fun n ↦ by
          have h1 : Real.log (n + 1) ≤ powerSum n (-1) := (powerSum_bounds.2.1 n).1
          have h2 : powerSum n q ≤ (n + 1 : ℝ) ^ (q + 1) / min (q + 1) 1 :=
            (powerSum_bounds.2.2 q hq_gt n).2
          have hpow_eq : (n + 1 : ℝ) ^ (q - (-1 : ℝ)) = (n + 1 : ℝ) ^ (q + 1) := by ring_nf
          rw [hpow_eq]
          calc min (q + 1) 1 * Real.log (n + 1)
              = (n + 1 : ℝ) ^ (q + 1) * (Real.log (n + 1) /
                  ((n + 1 : ℝ) ^ (q + 1) / min (q + 1) 1)) := by
                  have hne : ((n : ℝ) + 1) ^ (q + 1) ≠ 0 :=
                    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) (q + 1)).ne'
                  field_simp [hne, hq1_pos.ne']
            _ ≤ (n + 1 : ℝ) ^ (q + 1) * (powerSum n (-1) / powerSum n q) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (powerSum_pos n (-1)).le h1 (powerSum_pos n q) h2)
                  (Real.rpow_nonneg (by positivity) _)
        exact tendsto_atTop_mono hlow
          ((Real.tendsto_log_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hq1_pos)
      · have hlow : ∀ n : ℕ, min (q + 1) 1 * (n + 1 : ℝ) ^ (-1 - p) ≤
            (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) := fun n ↦ by
          have h1 : 1 ≤ powerSum n p := (powerSum_bounds.1 p hp_lt n).1
          have h2 : powerSum n q ≤ (n + 1 : ℝ) ^ (q + 1) / min (q + 1) 1 :=
            (powerSum_bounds.2.2 q hq_gt n).2
          have hpow_eq : (n + 1 : ℝ) ^ (q - p) / ((n + 1 : ℝ) ^ (q + 1) / min (q + 1) 1) =
              min (q + 1) 1 * (n + 1 : ℝ) ^ (-1 - p) := by
            calc ((n : ℝ) + 1) ^ (q - p) / (((n : ℝ) + 1) ^ (q + 1) / min (q + 1) 1)
                = min (q + 1) 1 * (((n : ℝ) + 1) ^ (q - p) / ((n : ℝ) + 1) ^ (q + 1)) := by
                    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
              _ = min (q + 1) 1 * ((n : ℝ) + 1) ^ (-1 - p) := by
                    rw [← Real.rpow_sub (by positivity)]
                    congr 2
                    ring
          calc min (q + 1) 1 * (n + 1 : ℝ) ^ (-1 - p)
              = (n + 1 : ℝ) ^ (q - p) * (1 / ((n + 1 : ℝ) ^ (q + 1) / min (q + 1) 1)) := by
                  rw [← hpow_eq]; ring
            _ ≤ (n + 1 : ℝ) ^ (q - p) * (powerSum n p / powerSum n q) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (powerSum_pos n p).le h1 (powerSum_pos n q) h2)
                  (Real.rpow_nonneg (by positivity) _)
        exact tendsto_atTop_mono hlow
          (((tendsto_rpow_atTop (by linarith)).comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hq1_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hdiv_tend ((K + 2) / 2))
  linarith [hbound N, hN N le_rfl]

/-- **Theorem `nana`**: on a locally convex space, TFAE:
(i) `T` is Cesàro-bounded (`M_0`-bounded),
(ii) `T` is `M_p`-bounded for some `p > -1`,
(iii) `T` is `M_p`-bounded for all `p > -1`. -/
theorem isOpMatrixBounded_cesaroMatrix_tfae {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    (T : E →L[𝕜] E) :
    List.TFAE
      [ IsOpMatrixBounded (cesaroMatrix : ℕ → ℕ → 𝕜) T,
        ∃ p : ℝ, -1 < p ∧ IsOpMatrixBounded (powerMatrix (𝕜 := 𝕜) p) T,
        ∀ p : ℝ, -1 < p → IsOpMatrixBounded (powerMatrix (𝕜 := 𝕜) p) T ] := by
  tfae_have 1 → 3 := fun h p hp ↦ by
    rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)] at h
    have hcmp : p ≤ 0 ∨ (-1 < (0 : ℝ) ∧ (0 : ℝ) < p) := by
      rcases le_or_gt p 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨by norm_num, h0⟩
    exact schubert_op_bounded (isProbabilityMatrix_powerMatrix 0).lowerTriangular
      (pairPropC_powerMatrix hcmp) h
  tfae_have 3 → 2 := fun h ↦ ⟨0, by norm_num, h 0 (by norm_num)⟩
  tfae_have 2 → 1 := by
    rintro ⟨p, hp, hTp⟩
    rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
    have hcmp : (0 : ℝ) ≤ p ∨ (-1 < p ∧ p < 0) := by
      rcases le_or_gt 0 p with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨hp, h0⟩
    exact schubert_op_bounded (isProbabilityMatrix_powerMatrix p).lowerTriangular
      (pairPropC_powerMatrix hcmp) hTp
  tfae_finish

/-- **Proposition `cordero`**: `(M_p, M_q)` satisfies `(*2C)` whenever `-1 < p` and `-1 ≤ q`. -/
theorem pairProp2C_powerMatrix {p q : ℝ} (hp : -1 < p) (hq : -1 ≤ q) :
    PairProp2C (powerMatrix (𝕜 := 𝕜) p) (powerMatrix q) := by
  have hpq : q ≤ p ∨ (-1 < p ∧ p < q) := by
    rcases le_or_gt q p with hle | hgt
    · exact Or.inl hle
    · exact Or.inr ⟨hp, hgt⟩
  have hC := pairPropC_powerMatrix (𝕜 := 𝕜) hpq
  have hAtri := isTriangleMatrix_powerMatrix (𝕜 := 𝕜) p
  have hBtri := ((SequenceSpace.isTriangleMatrix_def _).1
    (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) q)).1
  rw [pairProp2C_iff_triMatrixMul_triMatrixInv hAtri hBtri]
  refine ⟨(pairPropC_iff_triMatrixMul_triMatrixInv hAtri hBtri).1 hC, ?_⟩
  rw [hasColTendstoZero_def]
  intro k
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) q)
        (SequenceSpace.triMatrixInv (powerMatrix p)) n k‖ ≤
      (powerSum k p * |((k + 1 : ℝ) ^ q / (k + 1 : ℝ) ^ p -
        (k + 2 : ℝ) ^ q / (k + 2 : ℝ) ^ p)|) * (powerSum n q)⁻¹ := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hden_pos : 0 < powerSum k p / powerSum n q :=
      div_pos (powerSum_pos k p) (powerSum_pos n q)
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    calc ‖SequenceSpace.triMatrixMul (weightedProbMatrix (𝕜 := 𝕜) fun j ↦ (j + 1 : ℝ) ^ q)
            (SequenceSpace.triMatrixInv (weightedProbMatrix fun j ↦ (j + 1 : ℝ) ^ p)) n k‖
        = |(powerSum k p / powerSum n q) *
            (((k : ℝ) + 1) ^ q / ((k : ℝ) + 1) ^ p -
              (((k + 1 : ℕ) : ℝ) + 1) ^ q / (((k + 1 : ℕ) : ℝ) + 1) ^ p)| := by
              rw [triMatrixMul_weightedProbMatrix_inv (powerWeight_pos q) (powerWeight_pos p) n k,
                ite_eq_left (by omega : k < n), RCLike.norm_ofReal]
              rfl
      _ = (powerSum k p / powerSum n q) *
            |((k : ℝ) + 1) ^ q / ((k : ℝ) + 1) ^ p -
              ((k : ℝ) + 2) ^ q / ((k : ℝ) + 2) ^ p| := by
              rw [abs_mul, abs_of_pos hden_pos, Nat.cast_add, Nat.cast_one, add_assoc (k : ℝ) 1 1,
                h11]
      _ ≤ (powerSum k p * |((k : ℝ) + 1) ^ q / ((k : ℝ) + 1) ^ p -
            ((k : ℝ) + 2) ^ q / ((k : ℝ) + 2) ^ p|) * (powerSum n q)⁻¹ :=
              le_of_eq (by ring)
  have hlim : Tendsto (fun n : ℕ ↦
      (powerSum k p * |((k + 1 : ℝ) ^ q / (k + 1 : ℝ) ^ p -
        (k + 2 : ℝ) ^ q / (k + 2 : ℝ) ^ p)|) * (powerSum n q)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_inv_powerSum_of_neg_one_le hq).const_mul
      (powerSum k p * |((k + 1 : ℝ) ^ q / (k + 1 : ℝ) ^ p -
        (k + 2 : ℝ) ^ q / (k + 2 : ℝ) ^ p)|)
  exact tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

private lemma tendsto_weighted_tail_smul_pow_of_ergodic {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {w : ℕ → ℝ} (hw : ∀ k, 0 < w k) {T : E →L[𝕜] E}
    (hT : IsOpMatrixErgodic (weightedProbMatrix (𝕜 := 𝕜) w) T)
    (hratio : Tendsto (fun n : ℕ ↦ w (n + 1) / weightedSum w (n + 1)) atTop (𝓝 0))
    (x : E) :
    Tendsto (fun n : ℕ ↦
      ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • (T ^ (n + 1)) x)
      atTop (𝓝 0) := by
  obtain ⟨P, hP⟩ := (isOpMatrixErgodic_iff (weightedProbMatrix (𝕜 := 𝕜) w) T).1 hT
  set L := matrixOpSeq (weightedProbMatrix (𝕜 := 𝕜) w) (fun k ↦ T ^ k)
  have hdiff : Tendsto (fun n : ℕ ↦ L (n + 1) x - L n x) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ L (n + 1) x) atTop (𝓝 (P x)) :=
      (tendsto_add_atTop_iff_nat 1).2 (hP x)
    simpa only [sub_self] using hshift.sub (hP x)
  have hrec : ∀ n : ℕ, (L (n + 1) x - L n x) +
      ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • L n x =
      ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • (T ^ (n + 1)) x := by
    intro n
    have hSn : 0 < weightedSum w n := weightedSum_pos hw n
    have hSn1 : 0 < weightedSum w (n + 1) := weightedSum_pos hw (n + 1)
    set sumN : E := ∑ k ∈ Finset.range (n + 1), (w k : 𝕜) • (T ^ k) x
    have hLn : L n x = ((weightedSum w n : ℝ) : 𝕜)⁻¹ • sumN := by
      rw [matrixOpSeq_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [weightedProbMatrix_def, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 hk)),
        smul_smul]
      congr 2
      simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
      congr 1
      ring
    have hLn1 : L (n + 1) x = ((weightedSum w (n + 1) : ℝ) : 𝕜)⁻¹ •
        (sumN + (w (n + 1) : 𝕜) • (T ^ (n + 1)) x) := by
      rw [matrixOpSeq_apply, Finset.sum_range_succ, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n + 1 := (Nat.le_of_lt_succ (Finset.mem_range.1 hk)).trans (Nat.le_succ n)
        rw [weightedProbMatrix_def, ite_eq_left hkn, smul_smul]
        congr 2
        simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        congr 1
        ring
      · rw [weightedProbMatrix_def, ite_eq_left le_rfl, smul_smul]
        congr 2
        simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        congr 1
        ring
    have hmod : (L (n + 1) x - L n x) +
        ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • L n x =
        (((weightedSum w (n + 1) : ℝ) : 𝕜)⁻¹ - (((weightedSum w n : ℝ) : 𝕜)⁻¹ -
          ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) *
            ((weightedSum w n : ℝ) : 𝕜)⁻¹)) • sumN +
        (((weightedSum w (n + 1) : ℝ) : 𝕜)⁻¹ * (w (n + 1) : 𝕜)) • (T ^ (n + 1)) x := by
      rw [hLn1, hLn]
      module
    have hc1 : (((weightedSum w (n + 1) : ℝ) : 𝕜)⁻¹ - (((weightedSum w n : ℝ) : 𝕜)⁻¹ -
        ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) *
          ((weightedSum w n : ℝ) : 𝕜)⁻¹)) = 0 := by
      simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub]
      rw [← RCLike.ofReal_zero]
      congr 1
      have hsucc := weightedSum_succ w n
      field_simp [hSn.ne', hSn1.ne']
      linarith
    have hc2 : (((weightedSum w (n + 1) : ℝ) : 𝕜)⁻¹ * (w (n + 1) : 𝕜)) =
        ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) := by
      simp only [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
      congr 1
      rw [inv_mul_eq_div]
    rw [hmod, hc1, zero_smul, zero_add, hc2]
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • L n x) atTop (𝓝 0) := by
    have hc : Tendsto (fun n : ℕ ↦ ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜))
        atTop (𝓝 0) := by
      have h := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
      rw [RCLike.ofReal_zero] at h
      exact h.comp hratio
    simpa only [zero_smul] using hc.smul (hP x)
  have hsum_tend : Tendsto (fun n : ℕ ↦ (L (n + 1) x - L n x) +
      ((w (n + 1) / weightedSum w (n + 1) : ℝ) : 𝕜) • L n x) atTop (𝓝 0) := by
    simpa only [add_zero] using hdiff.add hterm2
  exact hsum_tend.congr hrec

/-- **Theorem `matermea`**: on a reflexive locally convex space, TFAE:
(i) `T` is mean ergodic (`M_0`-ergodic),
(ii) `T` is `M_p`-ergodic for some `p > -1`,
(iii) `T` is `M_p`-ergodic for all `p > -1`. -/
theorem isOpMatrixErgodic_cesaroMatrix_tfae {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
    (T : E →L[𝕜] E) :
    List.TFAE
      [ IsOpMatrixErgodic (cesaroMatrix : ℕ → ℕ → 𝕜) T,
        ∃ p : ℝ, -1 < p ∧ IsOpMatrixErgodic (powerMatrix (𝕜 := 𝕜) p) T,
        ∀ p : ℝ, -1 < p → IsOpMatrixErgodic (powerMatrix (𝕜 := 𝕜) p) T ] := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace_local (𝕜 := 𝕜) (E := E)
  have : BarrelledSpace 𝕜 E := ReflexiveSpace.barrelledSpace
  have hinv2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hstable_cesaro : ∀ {S : E →L[𝕜] E},
      (∀ x : E, Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (S ^ (n + 1)) x)
        atTop (𝓝 0)) →
      ∀ x : E, IsMatrixStable (cesaroMatrix : ℕ → ℕ → 𝕜) S x := by
    intro S hpow_tend x
    have h1 : Tendsto (fun n ↦ (S - ContinuousLinearMap.id 𝕜 E)
        (matrixOpSeq (cesaroMatrix : ℕ → ℕ → 𝕜) (fun k ↦ S ^ k) n x)) atTop (𝓝 0) := by
      have hid_eq : ∀ n : ℕ, (S - ContinuousLinearMap.id 𝕜 E)
          (matrixOpSeq (cesaroMatrix : ℕ → ℕ → 𝕜) (fun k ↦ S ^ k) n x) =
          ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : 𝕜) •
            (((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (S ^ (n + 1)) x) -
          ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • x := by
        intro n
        rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜), matrixOpSeq_apply, map_sum]
        have hS0 : powerSum n 0 = n + 1 := powerSum_zero_eq n
        have hcongr : ∑ i ∈ Finset.range (n + 1),
            (S - ContinuousLinearMap.id 𝕜 E) ((powerMatrix (𝕜 := 𝕜) 0 n i : 𝕜) • (S ^ i) x) =
            ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) •
              ∑ i ∈ Finset.range (n + 1), ((S ^ (i + 1)) x - (S ^ i) x) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          rw [map_smul, powerMatrix_def, ite_eq_left hin, hS0]
          simp only [Real.rpow_zero, one_div, sub_apply, ContinuousLinearMap.id_apply]
          have hpow1 : (S ^ (i + 1)) x = S ((S ^ i) x) := by rw [pow_succ']; rfl
          rw [hpow1]
        rw [hcongr, Finset.sum_range_sub (fun i ↦ (S ^ i) x) (n + 1), pow_zero,
          one_apply_eq_self, smul_sub, ← mul_smul, ← RCLike.ofReal_mul]
        congr 1
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        congr 2
        field_simp
      have hcoef : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : 𝕜))
          atTop (𝓝 1) := by
        have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
              fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ := by
            ext n; field_simp; ring
          rw [heq]
          simpa using tendsto_const_nhds.add hinv1
        have h := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 1
        rw [RCLike.ofReal_one] at h
        exact h.comp hr
      have hx_term : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • x) atTop (𝓝 0) := by
        have hr : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜)) atTop (𝓝 0) := by
          have h := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0
          rw [RCLike.ofReal_zero] at h
          exact h.comp hinv1
        simpa only [zero_smul] using hr.smul_const x
      have hterm1 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2) / ((n : ℝ) + 1) : ℝ) : 𝕜) •
          (((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (S ^ (n + 1)) x)) atTop (𝓝 0) := by
        simpa only [one_smul] using hcoef.smul (hpow_tend x)
      have hsub := hterm1.sub hx_term
      rw [sub_zero] at hsub
      exact hsub.congr fun n ↦ (hid_eq n).symm
    refine (isMatrixStable_iff _ S x).2 ⟨h1, h1.congr fun n ↦ ?_⟩
    rw [matrixOpSeq_comm_sub_id_apply]
  tfae_have 1 → 3 := by
    intro hCes p hp
    have hBdd : IsOpMatrixBounded (cesaroMatrix : ℕ → ℕ → 𝕜) T :=
      ((isOpMatrixErgodic_iff _ T).1 hCes).isMatrixBounded
    have hCes_w : IsOpMatrixErgodic (weightedProbMatrix (𝕜 := 𝕜) fun _ ↦ 1) T := by
      rwa [← powerMatrix_zero_eq_weightedProbMatrix, powerMatrix_zero_eq_cesaroMatrix]
    have hratio : Tendsto (fun n : ℕ ↦ (1 : ℝ) / weightedSum (fun _ ↦ (1 : ℝ)) (n + 1))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (1 : ℝ) / weightedSum (fun _ ↦ (1 : ℝ)) (n + 1)) =
          fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ := by
        ext n
        rw [weightedSum_const_one, one_div]
        push_cast
        ring_nf
      rw [heq]
      exact hinv2
    have hpow_tend : ∀ x : E,
        Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (T ^ (n + 1)) x) atTop (𝓝 0) :=
      fun x ↦ (tendsto_weighted_tail_smul_pow_of_ergodic (fun _ ↦ zero_lt_one) hCes_w
        hratio x).congr fun n ↦ by
          rw [weightedSum_const_one, one_div]
          congr 2
          push_cast
          ring
    have hPair0p : PairProp2C (cesaroMatrix : ℕ → ℕ → 𝕜) (powerMatrix p) := by
      rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
      exact pairProp2C_powerMatrix (by norm_num) hp.le
    exact isOpMatrixErgodic_of_isMatrixStable_of_reflexive isProbabilityMatrix_cesaroMatrix
      (isProbabilityMatrix_powerMatrix p) hPair0p hBdd (hstable_cesaro hpow_tend)
  tfae_have 3 → 2 := fun h ↦ ⟨0, by norm_num, h 0 (by norm_num)⟩
  tfae_have 2 → 1 := by
    rintro ⟨p, hp, hTp⟩
    have hBdd_p : IsOpMatrixBounded (powerMatrix (𝕜 := 𝕜) p) T :=
      ((isOpMatrixErgodic_iff _ T).1 hTp).isMatrixBounded
    have hex : ∃ p : ℝ, -1 < p ∧ IsOpMatrixBounded (powerMatrix (𝕜 := 𝕜) p) T := ⟨p, hp, hBdd_p⟩
    have hBdd_0 : IsOpMatrixBounded (cesaroMatrix : ℕ → ℕ → 𝕜) T :=
      ((isOpMatrixBounded_cesaroMatrix_tfae (𝕜 := 𝕜) T).out 2 1).1 hex
    have hratio : Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) + 1 : ℝ) ^ p / weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1))
        atTop (𝓝 0) := by
      have hup : ∀ n : ℕ, ((n + 1 : ℕ) + 1 : ℝ) ^ p /
          weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1) ≤
          max (p + 1) 1 * ((n : ℝ) + 2)⁻¹ := by
        intro n
        have hlow := (powerSum_bounds.2.2 p hp (n + 1)).1
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        change ((n + 1 : ℕ) + 1 : ℝ) ^ p / powerSum (n + 1) p ≤ _
        rw [hcast] at hlow ⊢
        have hp1_pos : 0 < max (p + 1) 1 := lt_max_of_lt_right one_pos
        calc ((n : ℝ) + 2) ^ p / powerSum (n + 1) p
            ≤ ((n : ℝ) + 2) ^ p / (((n : ℝ) + 2) ^ (p + 1) / max (p + 1) 1) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
          _ = max (p + 1) 1 * (((n : ℝ) + 2) ^ p / ((n : ℝ) + 2) ^ (p + 1)) := by
                rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
          _ = max (p + 1) 1 * ((n : ℝ) + 2)⁻¹ := by
                congr 1
                rw [Real.rpow_add_one (by positivity) p]
                field_simp [(powerWeight_pos p (n + 1)).ne']
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hinv2.const_mul (max (p + 1) 1))
        (fun n ↦ div_nonneg (by positivity) (powerSum_pos (n + 1) p).le) hup
    have hpow_tend : ∀ x : E,
        Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (T ^ (n + 1)) x) atTop (𝓝 0) := by
      intro x
      have hres := tendsto_weighted_tail_smul_pow_of_ergodic (powerWeight_pos p) hTp hratio x
      have hp1_pos : 0 < min (p + 1) 1 := lt_min (by linarith) one_pos
      have hb_norm : ∀ n : ℕ, ‖((powerSum (n + 1) p / ((n : ℝ) + 2) ^ (p + 1) : ℝ) : 𝕜)‖ ≤
          1 / min (p + 1) 1 := by
        intro n
        rw [RCLike.norm_ofReal, abs_of_pos (div_pos (powerSum_pos (n + 1) p) (by positivity))]
        have hup := (powerSum_bounds.2.2 p hp (n + 1)).2
        have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast] at hup
        calc powerSum (n + 1) p / ((n : ℝ) + 2) ^ (p + 1)
            ≤ (((n : ℝ) + 2) ^ (p + 1) / min (p + 1) 1) / ((n : ℝ) + 2) ^ (p + 1) :=
                div_le_div_of_nonneg_right hup (by positivity)
          _ = 1 / min (p + 1) 1 := by
                have hne : ((n : ℝ) + 2) ^ (p + 1) ≠ 0 := by positivity
                field_simp [hne, hp1_pos.ne']
      have hmul_eq : ∀ n : ℕ,
          ((powerSum (n + 1) p / ((n : ℝ) + 2) ^ (p + 1) : ℝ) : 𝕜) •
            ((((((n + 1 : ℕ) + 1 : ℝ) ^ p /
              weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1) : ℝ) : 𝕜)) • (T ^ (n + 1)) x) =
          ((((n : ℝ) + 2)⁻¹ : ℝ) : 𝕜) • (T ^ (n + 1)) x := fun n ↦ by
        rw [← mul_smul, ← RCLike.ofReal_mul]
        congr 2
        have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        change (powerSum (n + 1) p / ((n : ℝ) + 2) ^ (p + 1)) *
            (((n + 1 : ℕ) + 1 : ℝ) ^ p / powerSum (n + 1) p) = ((n : ℝ) + 2)⁻¹
        rw [hcast, Real.rpow_add_one (by positivity) p]
        field_simp [(powerSum_pos (n + 1) p).ne', (powerWeight_pos p (n + 1)).ne']
      rw [(PolynormableSpace.withSeminorms 𝕜 E).tendsto_nhds_atTop]
      rintro ⟨q, hq⟩ ε hε
      have hq0 : Tendsto (fun n : ℕ ↦ q (((((n + 1 : ℕ) + 1 : ℝ) ^ p /
          weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1) : ℝ) : 𝕜) • (T ^ (n + 1)) x))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (hq.tendsto 0).comp hres
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hq0 (ε * min (p + 1) 1) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← hmul_eq n, sub_zero, map_smul_eq_mul]
      have hqn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg q _)] at hqn
      calc ‖((powerSum (n + 1) p / ((n : ℝ) + 2) ^ (p + 1) : ℝ) : 𝕜)‖ *
            q (((((n + 1 : ℕ) + 1 : ℝ) ^ p /
              weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1) : ℝ) : 𝕜) • (T ^ (n + 1)) x)
          ≤ (1 / min (p + 1) 1) *
              q (((((n + 1 : ℕ) + 1 : ℝ) ^ p /
                weightedSum (fun k ↦ (k + 1 : ℝ) ^ p) (n + 1) : ℝ) : 𝕜) • (T ^ (n + 1)) x) :=
              mul_le_mul_of_nonneg_right (hb_norm n) (apply_nonneg q _)
        _ < (1 / min (p + 1) 1) * (ε * min (p + 1) 1) :=
              mul_lt_mul_of_pos_left hqn (by positivity)
        _ = ε := by field_simp [hp1_pos.ne']
    have hPair0 : PairProp2C (cesaroMatrix : ℕ → ℕ → 𝕜) cesaroMatrix := by
      rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
      exact pairProp2C_powerMatrix (by norm_num) (by norm_num)
    exact isOpMatrixErgodic_of_isMatrixStable_of_reflexive isProbabilityMatrix_cesaroMatrix
      isProbabilityMatrix_cesaroMatrix hPair0 hBdd_0 (hstable_cesaro hpow_tend)
  tfae_finish

end SectionFiveResults

end Papers.arxiv_2605_25684
