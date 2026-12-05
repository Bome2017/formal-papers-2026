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

public import Papers.arxiv_2605_25684.Variants

import PaperLib.Analysis.LocallyConvex.Reflexive
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The (BE)-Property, Cesàro-to-$M_{-1}$ Ergodicity, and Intermediate Subexponential Weights

This module formalizes Section 6 of Daniel Santacreu and Pablo Sevilla-Peris,
*"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`),
together with concrete finite-dimensional Hilbert-space instantiations.

## Main declarations

* **The `(BE)`-property**: `SatisfiesBEProperty`, `satisfiesBEProperty_def`,
  `satisfiesBEProperty_iff`, `satisfiesBEProperty_of_pairProp`,
  `satisfiesBEProperty_idMatrix_cesaroMatrix`.
* **Cesàro-boundedness implies $M_{-1}$-ergodicity (`Proposition id 0 -1`)**:
  `satisfiesBEProperty_cesaroMatrix_powerMatrix_neg_one`,
  `isOpMatrixErgodic_powerMatrix_neg_one_of_cesaroBounded`.
* **Intermediate subexponential weight $f(x) = e^{2\sqrt{x}}/\sqrt{x}$**:
  `sqrtExpWeight`, `sqrtExpWeight_def`, `sqrtExpSum`, `sqrtExpSum_def`, `sqrtExpSum_zero`,
  `sqrtExpSum_succ`, `sqrtExpMatrix`, `sqrtExpMatrix_def`, `isProbabilityMatrix_sqrtExpMatrix`,
  `isTriangleMatrix_sqrtExpMatrix`, `triMatrixInv_sqrtExpMatrix_eq`,
  `satisfiesBEProperty_idMatrix_sqrtExpMatrix`,
  `satisfiesBEProperty_sqrtExpMatrix_cesaroMatrix`.
* **Benchmark instantiation**: `cesaro_ergodic_id_euclideanFinTwo`.

## Source correspondence

* **Section 6** (*Passing from boundedness to ergodicity*,
  `SantacreuSevilla_final.tex` lines 1022–1154):
  - Definition of `(BE)`-property & sufficient criterion:
    `SatisfiesBEProperty`, `satisfiesBEProperty_def`, `satisfiesBEProperty_iff`,
    `satisfiesBEProperty_of_pairProp`.
  - Pair $(\mathrm{id}, M_0)$: `satisfiesBEProperty_idMatrix_cesaroMatrix`.
  - Proposition `id 0 -1`: `satisfiesBEProperty_cesaroMatrix_powerMatrix_neg_one`,
    `isOpMatrixErgodic_powerMatrix_neg_one_of_cesaroBounded`.
  - Subexponential matrix $M_f$ for $f(x) = e^{2\sqrt{x}}/\sqrt{x}$:
    `sqrtExpWeight`, `sqrtExpSum`, `sqrtExpMatrix`,
    `satisfiesBEProperty_idMatrix_sqrtExpMatrix`,
    `satisfiesBEProperty_sqrtExpMatrix_cesaroMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2605_25684

universe u

/-- A pair `(A, B)` of scalar matrices satisfies the **`(BE)`-property** over `𝕜` if every
`A`-bounded continuous linear operator on every reflexive Hausdorff locally convex space over `𝕜`
is `B`-ergodic (Section 6). -/
def SatisfiesBEProperty {𝕜 : Type u} [RCLike 𝕜] (A B : ℕ → ℕ → 𝕜) : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
    (T : E →L[𝕜] E), IsOpMatrixBounded A T → IsOpMatrixErgodic B T

/-- Definitional unfolding of `SatisfiesBEProperty`. -/
theorem satisfiesBEProperty_def {𝕜 : Type u} [RCLike 𝕜] (A B : ℕ → ℕ → 𝕜) :
    SatisfiesBEProperty A B =
      (∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
        [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
        [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
        (T : E →L[𝕜] E), IsOpMatrixBounded A T → IsOpMatrixErgodic B T) := rfl

/-- Equivalence characterization of `SatisfiesBEProperty`. -/
@[simp, grind =]
theorem satisfiesBEProperty_iff {𝕜 : Type u} [RCLike 𝕜] {A B : ℕ → ℕ → 𝕜} :
    SatisfiesBEProperty A B ↔
      ∀ {E : Type u} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
        [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
        [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
        (T : E →L[𝕜] E), IsOpMatrixBounded A T → IsOpMatrixErgodic B T := Iff.rfl

private lemma sum_range_succ_eq_two {α : Type*} [NonUnitalNonAssocSemiring α]
    (n k : ℕ) (hk : k < n) (f g : ℕ → α)
    (hg : ∀ j ≤ n, j ≠ k → j ≠ k + 1 → g j = 0) :
    ∑ j ∈ Finset.range (n + 1), f j * g j = f k * g k + f (k + 1) * g (k + 1) := by
  have h1 : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have h2 : k + 1 ∈ (Finset.range (n + 1)).erase k :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  have hz : ∑ j ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), f j * g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [hg j (Nat.le_of_lt_succ (Finset.mem_range.1 hj.2.2)) hj.2.1 hj.1, mul_zero]
  rw [hz, add_zero]

section SectionSixResults

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Sufficient criterion for `(A, B)` to satisfy the `(BE)`-property (Section 6, via Theorem
`reflexive A Bergodic`). -/
theorem satisfiesBEProperty_of_pairProp {A B : ℕ → ℕ → 𝕜}
    (hA : IsProbabilityMatrix A) (hB : IsProbabilityMatrix B)
    (hCol0 : Tendsto (fun n ↦ B n 0) atTop (𝓝 0)) (hAB : PairPropC A B)
    (hDiff : PairProp3C A (SequenceSpace.triMatrixMul B diffMatrix)) :
    SatisfiesBEProperty A B :=
  fun _ hT ↦ isOpMatrixErgodic_of_isOpMatrixBounded_of_reflexive hA hB hCol0 hAB hDiff hT

private lemma triMatrixMul_cesaroMatrix_diffMatrix (n k : ℕ) :
    SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix n k =
      if k = n then ((n + 1 : 𝕜)⁻¹) else 0 := by
  rw [SequenceSpace.triMatrixMul_apply]
  by_cases hkn : k ≤ n
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [ite_eq_left rfl, Finset.sum_eq_single k]
      · simp [cesaroMatrix_apply, diffMatrix_apply]
      · intro j hj hjk
        have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        simp [diffMatrix_apply, hjk.symm, show ¬ (j = k + 1) by omega]
      · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
    · rw [ite_eq_right hlt.ne, sum_range_succ_eq_two n k hlt _ _ fun j _ hjk hjk1 ↦ by
        simp [diffMatrix_apply, hjk.symm, hjk1]]
      simp [cesaroMatrix_apply, hkn, show k + 1 ≤ n by omega, diffMatrix_apply]
  · rw [ite_eq_right (fun h ↦ hkn h.le)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      simp [diffMatrix_apply, show k ≠ j by omega, show j ≠ k + 1 by omega]

/-- The pair `(Id, M_0)` satisfies the `(BE)`-property (Section 6). -/
theorem satisfiesBEProperty_idMatrix_cesaroMatrix :
    SatisfiesBEProperty (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) cesaroMatrix := by
  refine satisfiesBEProperty_of_pairProp isProbabilityMatrix_idMatrix
    isProbabilityMatrix_cesaroMatrix ?_ ?_ ?_
  · have hbound : ∀ n : ℕ, ‖(cesaroMatrix (𝕜 := 𝕜) n 0 : 𝕜)‖ ≤ (n + 1 : ℝ)⁻¹ := by
      intro n
      have hinv : (((n : 𝕜) + 1)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) := by simp
      rw [cesaroMatrix_apply, ite_eq_left (Nat.zero_le n), hinv, RCLike.norm_ofReal,
        abs_of_pos (by positivity)]
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun n ↦ norm_nonneg _) hbound)
  · rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
    exact pairPropC_idMatrix_powerMatrix 0
  · have hBtri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix) :=
      isLowerTriangularMatrix_diffMatrix.triMatrixMul _
    refine ⟨_, hBtri, hBtri.triMatrixMul_id_right,
      (hasRowSumTendstoZero_iff_of_isLowerTriangular hBtri).2 ?_⟩
    have hsum_eq : (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
        ‖SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix n i‖) =
        fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ := by
      ext n
      rw [Finset.sum_eq_single n]
      · have hinv : (((n : 𝕜) + 1)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) := by simp
        rw [triMatrixMul_cesaroMatrix_diffMatrix, ite_eq_left rfl, hinv, RCLike.norm_ofReal,
          abs_of_pos (by positivity)]
      · intro i _ hin
        rw [triMatrixMul_cesaroMatrix_diffMatrix, ite_eq_right hin, norm_zero]
      · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_self n))).elim
    rw [hsum_eq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma triMatrixMul_powerMatrix_neg_one_diffMatrix_mul_inv_bound (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ‖SequenceSpace.triMatrixMul
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
        (SequenceSpace.triMatrixInv (powerMatrix 0)) n k‖ ≤
      3 / powerSum n (-1) := by
  have hS_pos : 0 < powerSum n (-1) := powerSum_pos n (-1)
  have hd : ∀ j : ℕ,
      SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix n j =
      if j < n then
        ((((j + 1 : ℝ)⁻¹ - (j + 2 : ℝ)⁻¹) / powerSum n (-1) : ℝ) : 𝕜)
      else if j = n then (((n + 1 : ℝ)⁻¹ / powerSum n (-1) : ℝ) : 𝕜)
      else 0 := by
    intro j
    rw [SequenceSpace.triMatrixMul_apply]
    by_cases hjn : j < n
    · rw [ite_eq_left hjn, sum_range_succ_eq_two n j hjn _ _ fun i _ hij hij1 ↦ by
        simp [diffMatrix_apply, hij.symm, hij1]]
      simp only [powerMatrix_def, hjn.le, ↓reduceIte, show j + 1 ≤ n from hjn, Real.rpow_neg_one,
        diffMatrix_apply, show ¬ (j = j + 1) by omega, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    · rw [ite_eq_right hjn]
      by_cases heq : j = n
      · subst heq
        rw [ite_eq_left rfl, Finset.sum_eq_single j]
        · simp [powerMatrix_def, diffMatrix_apply, Real.rpow_neg_one]
        · intro i hi hij
          have hij_le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          simp [diffMatrix_apply, hij.symm, show ¬ (i = j + 1) by omega]
        · intro hj; exact (hj (Finset.mem_range.2 (Nat.lt_succ_self j))).elim
      · rw [ite_eq_right heq]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
          simp [diffMatrix_apply, show j ≠ i by omega, show i ≠ j + 1 by omega]
  have hM0_inv : ∀ j k : ℕ,
      SequenceSpace.triMatrixInv (powerMatrix (𝕜 := 𝕜) 0) j k =
      if k = j then ((j + 1 : ℝ) : 𝕜)
      else if j = k + 1 then ((-(k + 1 : ℝ) : ℝ) : 𝕜)
      else 0 := by
    intro j k
    rw [triMatrixInv_powerMatrix_eq 0, weightedProbInv_def]
    simp only [Real.rpow_zero, div_one, weightedSum_const_one, Nat.cast_add, Nat.cast_one]
  have hc : ∀ k ≤ n,
      SequenceSpace.triMatrixMul
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
        (SequenceSpace.triMatrixInv (powerMatrix 0)) n k =
      if k + 1 < n then (((2 / ((k + 2 : ℝ) * (k + 3)) / powerSum n (-1) : ℝ)) : 𝕜)
      else if k + 1 = n then ((((-((k : ℝ)) / (k + 2)) / powerSum n (-1) : ℝ)) : 𝕜)
      else (((1 / powerSum n (-1) : ℝ)) : 𝕜) := by
    intro k hk
    rw [SequenceSpace.triMatrixMul_apply]
    by_cases hk1_lt : k + 1 < n
    · have hkn : k < n := by omega
      rw [ite_eq_left hk1_lt, sum_range_succ_eq_two n k hkn _ _ fun j _ hjk hjk1 ↦ by
        rw [hM0_inv, ite_eq_right hjk.symm, ite_eq_right hjk1]]
      rw [hd k, ite_eq_left hkn, hd (k + 1), ite_eq_left hk1_lt,
        hM0_inv k k, ite_eq_left rfl, hM0_inv (k + 1) k, ite_eq_right (by omega), ite_eq_left rfl,
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
      congr 1
      push_cast
      field_simp [hS_pos.ne']
      ring
    · rw [ite_eq_right hk1_lt]
      by_cases hk1_eq : k + 1 = n
      · subst hk1_eq
        rw [ite_eq_left rfl, sum_range_succ_eq_two (k + 1) k (Nat.lt_succ_self k) _ _
          fun j _ hjk hjk1 ↦ by rw [hM0_inv, ite_eq_right hjk.symm, ite_eq_right hjk1]]
        rw [hd k, ite_eq_left (Nat.lt_succ_self k), hd (k + 1),
          ite_eq_right (lt_irrefl (k + 1)), ite_eq_left rfl,
          hM0_inv k k, ite_eq_left rfl, hM0_inv (k + 1) k, ite_eq_right (by omega), ite_eq_left rfl,
          ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
        congr 1
        push_cast
        field_simp [hS_pos.ne']
        ring
      · have hkn : k = n := by omega
        subst hkn
        rw [ite_eq_right hk1_eq, Finset.sum_eq_single k]
        · rw [hd k, ite_eq_right (lt_irrefl k), ite_eq_left rfl, hM0_inv k k, ite_eq_left rfl,
            ← RCLike.ofReal_mul]
          congr 1
          field_simp [hS_pos.ne']
        · intro j hj hjk
          have hjk_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
          rw [hM0_inv, ite_eq_right hjk.symm, ite_eq_right (by omega), mul_zero]
        · intro hk'; exact (hk' (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
  rcases n with _ | m
  · rw [Finset.sum_range_one, hc 0 le_rfl]
    simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have htail : ∑ k ∈ Finset.range m,
        ‖SequenceSpace.triMatrixMul
          (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
          (SequenceSpace.triMatrixInv (powerMatrix 0)) (m + 1) k‖ ≤
        1 / powerSum (m + 1) (-1) := by
      have hterm : ∀ k ∈ Finset.range m,
          ‖SequenceSpace.triMatrixMul
            (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
            (SequenceSpace.triMatrixInv (powerMatrix 0)) (m + 1) k‖ =
          (2 * ((k + 2 : ℝ)⁻¹ - (k + 3 : ℝ)⁻¹)) / powerSum (m + 1) (-1) := by
        intro k hk
        have hkm : k < m := Finset.mem_range.1 hk
        rw [hc k (by omega), ite_eq_left (by omega), RCLike.norm_ofReal,
          abs_of_nonneg (by positivity)]
        congr 1
        field_simp
        ring
      have hrew : ∀ i : ℕ, (i + 2 : ℝ)⁻¹ - (i + 3 : ℝ)⁻¹ =
          ((i : ℝ) + 2)⁻¹ - (((i + 1 : ℕ) : ℝ) + 2)⁻¹ := fun i ↦ by
        push_cast
        ring_nf
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
      simp_rw [hrew]
      rw [Finset.sum_range_sub' (fun k : ℕ ↦ (k + 2 : ℝ)⁻¹) m]
      simp only [Nat.cast_zero, zero_add]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      have hnonneg : (0 : ℝ) ≤ (m + 2 : ℝ)⁻¹ := by positivity
      linarith
    have hm_term : ‖SequenceSpace.triMatrixMul
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
        (SequenceSpace.triMatrixInv (powerMatrix 0)) (m + 1) m‖ ≤
        1 / powerSum (m + 1) (-1) := by
      rw [hc m (Nat.le_succ m), ite_eq_right (lt_irrefl (m + 1)), ite_eq_left rfl,
        RCLike.norm_ofReal, abs_div, abs_of_pos hS_pos]
      refine div_le_div_of_nonneg_right ?_ hS_pos.le
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (by positivity)).trans zero_le_one
    have hm1_term : ‖SequenceSpace.triMatrixMul
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
        (SequenceSpace.triMatrixInv (powerMatrix 0)) (m + 1) (m + 1)‖ =
        1 / powerSum (m + 1) (-1) := by
      rw [hc (m + 1) le_rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        RCLike.norm_ofReal, abs_of_pos (by positivity)]
    have h3 : 1 / powerSum (m + 1) (-1) + 1 / powerSum (m + 1) (-1) +
        1 / powerSum (m + 1) (-1) = 3 / powerSum (m + 1) (-1) := by ring
    linarith

/-- `(M_0, M_{-1})` satisfies the `(BE)`-property (Proposition `id 0 -1`). -/
theorem satisfiesBEProperty_cesaroMatrix_powerMatrix_neg_one :
    SatisfiesBEProperty (cesaroMatrix : ℕ → ℕ → 𝕜) (powerMatrix (-1)) := by
  rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
  refine satisfiesBEProperty_of_pairProp (isProbabilityMatrix_powerMatrix 0)
    (isProbabilityMatrix_powerMatrix (-1)) ?_
    (pairPropC_powerMatrix (Or.inl (by norm_num))) ?_
  · have hbound : ∀ n : ℕ, ‖(powerMatrix (𝕜 := 𝕜) (-1) n 0 : 𝕜)‖ ≤ (powerSum n (-1))⁻¹ := by
      intro n
      rw [powerMatrix_def, ite_eq_left (Nat.zero_le n), RCLike.norm_ofReal,
        abs_of_pos (div_pos (powerWeight_pos (-1) 0) (powerSum_pos n (-1)))]
      simp [one_div]
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_powerSum_of_neg_one_le le_rfl) (fun n ↦ norm_nonneg _) hbound)
  · have hBtri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix) :=
      isLowerTriangularMatrix_diffMatrix.triMatrixMul _
    have hCTri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul
          (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) (-1)) diffMatrix)
          (SequenceSpace.triMatrixInv (powerMatrix 0))) :=
      ((SequenceSpace.isTriangleMatrix_def _).1
        (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) 0).triMatrixInv_isTriangleMatrix).1.triMatrixMul _
    rw [pairProp3C_iff_triMatrixMul_triMatrixInv (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) 0) hBtri,
      hasRowSumTendstoZero_iff_of_isLowerTriangular hCTri]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_comm, div_eq_mul_inv, zero_mul] using
        (tendsto_inv_powerSum_of_neg_one_le le_rfl).const_mul (3 : ℝ))
      (fun n ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
      (triMatrixMul_powerMatrix_neg_one_diffMatrix_mul_inv_bound (𝕜 := 𝕜))

/-- **Proposition `id 0 -1`**: every Cesàro-bounded continuous linear operator on a reflexive
Hausdorff locally convex space is `M_{-1}`-ergodic. -/
theorem isOpMatrixErgodic_powerMatrix_neg_one_of_cesaroBounded
    {E : Type u} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [ReflexiveSpace 𝕜 E]
    (T : E →L[𝕜] E) (hT : IsOpMatrixBounded (cesaroMatrix : ℕ → ℕ → 𝕜) T) :
    IsOpMatrixErgodic (powerMatrix (𝕜 := 𝕜) (-1)) T :=
  satisfiesBEProperty_cesaroMatrix_powerMatrix_neg_one T hT

section SubexponentialWeight

/-- Subexponential weight `f(k + 1) = exp(2 √(k + 1)) / √(k + 1)` from Section 6. -/
noncomputable def sqrtExpWeight (k : ℕ) : ℝ :=
  Real.exp (2 * Real.sqrt (k + 1)) / Real.sqrt (k + 1)

/-- Definitional unfolding of `sqrtExpWeight`. -/
theorem sqrtExpWeight_def (k : ℕ) :
    sqrtExpWeight k = Real.exp (2 * Real.sqrt (k + 1)) / Real.sqrt (k + 1) := rfl

lemma sqrtExpWeight_pos (k : ℕ) : 0 < sqrtExpWeight k :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))

/-- Partial sums `S(n + 1, f) = ∑_{i=0}^n f(i)` of `sqrtExpWeight`. -/
noncomputable def sqrtExpSum (n : ℕ) : ℝ := weightedSum sqrtExpWeight n

/-- Definitional unfolding of `sqrtExpSum`. -/
theorem sqrtExpSum_def (n : ℕ) :
    sqrtExpSum n = ∑ i ∈ Finset.range (n + 1), sqrtExpWeight i := rfl

@[simp] theorem sqrtExpSum_zero : sqrtExpSum 0 = Real.exp 2 := by
  simp [sqrtExpSum_def, sqrtExpWeight_def]

theorem sqrtExpSum_succ (n : ℕ) :
    sqrtExpSum (n + 1) = sqrtExpSum n + sqrtExpWeight (n + 1) :=
  weightedSum_succ sqrtExpWeight n

lemma sqrtExpSum_pos (n : ℕ) : 0 < sqrtExpSum n := weightedSum_pos sqrtExpWeight_pos n

/-- Subexponential probability matrix `M_f` for `f(x) = e^{2√x}/√x` (Section 6). -/
noncomputable def sqrtExpMatrix (n k : ℕ) : 𝕜 :=
  weightedProbMatrix sqrtExpWeight n k

/-- Definitional unfolding of `sqrtExpMatrix`. -/
theorem sqrtExpMatrix_def (n k : ℕ) :
    (sqrtExpMatrix n k : 𝕜) =
      if k ≤ n then ((sqrtExpWeight k / sqrtExpSum n : ℝ) : 𝕜) else 0 := rfl

/-- `sqrtExpMatrix` is a probability matrix. -/
theorem isProbabilityMatrix_sqrtExpMatrix :
    IsProbabilityMatrix (sqrtExpMatrix : ℕ → ℕ → 𝕜) :=
  isProbabilityMatrix_weightedProbMatrix sqrtExpWeight_pos

/-- `sqrtExpMatrix` is a triangle matrix. -/
theorem isTriangleMatrix_sqrtExpMatrix :
    SequenceSpace.IsTriangleMatrix (sqrtExpMatrix : ℕ → ℕ → 𝕜) :=
  isTriangleMatrix_weightedProbMatrix sqrtExpWeight_pos

/-- Explicit bidiagonal inverse of `sqrtExpMatrix`. -/
theorem triMatrixInv_sqrtExpMatrix_eq :
    SequenceSpace.triMatrixInv (sqrtExpMatrix : ℕ → ℕ → 𝕜) =
      weightedProbInv sqrtExpWeight :=
  triMatrixInv_weightedProbMatrix_eq sqrtExpWeight_pos

private lemma exp_div_self_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.exp u / u ≤ Real.exp v / v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rfl
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ Real.exp t / t) (Set.Icc u v) := fun t ht ↦
    (Real.differentiableAt_exp.div differentiableAt_id
      (by simp only [id_eq]; linarith [ht.1])).differentiableWithinAt
  have hderiv : ∀ t ∈ Set.Ioo u v,
      HasDerivAt (fun s : ℝ ↦ Real.exp s / s)
        ((Real.exp t * t - Real.exp t * 1) / t ^ 2) t := fun t ht ↦
    (Real.hasDerivAt_exp t).div (hasDerivAt_id t) (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp t / t) _ hlt
    hdiff.continuousOn hderiv
  have hc1 : 1 < c := hu.trans_lt hc.1
  have hderiv_nonneg : 0 ≤ (Real.exp c * c - Real.exp c * 1) / c ^ 2 := by
    have hnum : 0 ≤ Real.exp c * (c - 1) := mul_nonneg (Real.exp_pos c).le (by linarith)
    have heq : Real.exp c * c - Real.exp c * 1 = Real.exp c * (c - 1) := by ring
    rw [heq]
    exact div_nonneg hnum (by positivity)
  have hsub : 0 < v - u := sub_pos.2 hlt
  rw [eq_div_iff hsub.ne'] at hslope
  nlinarith

private lemma sqrtExpWeight_fun_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp (2 * Real.sqrt a) / Real.sqrt a ≤
      Real.exp (2 * Real.sqrt b) / Real.sqrt b := by
  have hsq_a : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha
  have hsq_ab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have h1 : Real.exp (Real.sqrt a) / Real.sqrt a ≤ Real.exp (Real.sqrt b) / Real.sqrt b :=
    exp_div_self_mono hsq_a hsq_ab
  have h2 : Real.exp (Real.sqrt a) ≤ Real.exp (Real.sqrt b) := Real.exp_le_exp.2 hsq_ab
  have hmul : (Real.exp (Real.sqrt a) / Real.sqrt a) * Real.exp (Real.sqrt a) ≤
      (Real.exp (Real.sqrt b) / Real.sqrt b) * Real.exp (Real.sqrt b) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (by positivity))
  have heq_a : Real.exp (2 * Real.sqrt a) / Real.sqrt a =
      (Real.exp (Real.sqrt a) / Real.sqrt a) * Real.exp (Real.sqrt a) := by
    rw [two_mul, Real.exp_add, div_mul_eq_mul_div]
  have heq_b : Real.exp (2 * Real.sqrt b) / Real.sqrt b =
      (Real.exp (Real.sqrt b) / Real.sqrt b) * Real.exp (Real.sqrt b) := by
    rw [two_mul, Real.exp_add, div_mul_eq_mul_div]
  rw [heq_a, heq_b]
  exact hmul

lemma sqrtExpWeight_monotone : Monotone sqrtExpWeight :=
  monotone_nat_of_le_succ fun k ↦
    sqrtExpWeight_fun_mono (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; linarith)

private lemma mvt_exp_two_sqrt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b,
      Real.exp (2 * Real.sqrt b) - Real.exp (2 * Real.sqrt a) =
        (Real.exp (2 * Real.sqrt c) / Real.sqrt c) * (b - a) := by
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ Real.exp (2 * Real.sqrt t)) (Set.Icc a b) :=
    fun t ht ↦ ((Real.hasDerivAt_sqrt
      (ha.trans_le ht.1).ne').const_mul 2).exp.differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ Real.exp (2 * Real.sqrt s))
        (Real.exp (2 * Real.sqrt t) / Real.sqrt t) t := fun t ht ↦ by
    have h := ((Real.hasDerivAt_sqrt (ha.trans ht.1).ne').const_mul 2).exp
    have heq : Real.exp (2 * Real.sqrt t) * (2 * (1 / (2 * Real.sqrt t))) =
        Real.exp (2 * Real.sqrt t) / Real.sqrt t := by
      have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 (ha.trans ht.1)).ne'
      field_simp
    rwa [heq] at h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ ↦ Real.exp (2 * Real.sqrt t)) _ hab hdiff.continuousOn hderiv
  refine ⟨c, hc, ?_⟩
  rw [eq_div_iff (sub_pos.2 hab).ne'] at hslope
  exact hslope.symm

lemma sqrtExpSum_le (n : ℕ) : sqrtExpSum n ≤ 2 * Real.exp (2 * Real.sqrt (n + 1)) := by
  have hstep : ∀ k : ℕ, sqrtExpWeight k ≤
      Real.exp (2 * Real.sqrt (k + 2)) - Real.exp (2 * Real.sqrt (k + 1)) := by
    intro k
    obtain ⟨c, hc, heq⟩ := mvt_exp_two_sqrt (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ))
      (by positivity) (by linarith)
    have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
    rw [hsub, mul_one] at heq
    have hmono := sqrtExpWeight_fun_mono (by linarith) hc.1.le
    rw [← sqrtExpWeight_def] at hmono
    rw [heq]
    exact hmono
  have hcast_exp : ∀ k : ℕ,
      Real.exp (2 * Real.sqrt ((k : ℝ) + 2)) - Real.exp (2 * Real.sqrt ((k : ℝ) + 1)) =
      Real.exp (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) -
        Real.exp (2 * Real.sqrt ((k : ℝ) + 1)) := fun k ↦ by
    push_cast
    ring_nf
  have htail : ∑ k ∈ Finset.range n, sqrtExpWeight k ≤
      Real.exp (2 * Real.sqrt (n + 1)) - Real.exp 2 := by
    calc ∑ k ∈ Finset.range n, sqrtExpWeight k
        ≤ ∑ k ∈ Finset.range n,
            (Real.exp (2 * Real.sqrt (k + 2)) - Real.exp (2 * Real.sqrt (k + 1))) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∑ k ∈ Finset.range n,
            (Real.exp (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) -
              Real.exp (2 * Real.sqrt ((k : ℝ) + 1))) :=
            Finset.sum_congr rfl fun k _ ↦ hcast_exp k
      _ = Real.exp (2 * Real.sqrt (n + 1)) - Real.exp 2 := by
            rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.exp (2 * Real.sqrt (k + 1))) n]
            simp
  have hlast : sqrtExpWeight n ≤ Real.exp (2 * Real.sqrt (n + 1)) := by
    rw [sqrtExpWeight_def]
    exact div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))
  rw [sqrtExpSum_def, Finset.sum_range_succ]
  linarith [Real.exp_pos 2]

lemma sqrtExpSum_ge_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.exp (2 * Real.sqrt (n + 1)) ≤ sqrtExpSum n := by
  have hstep : ∀ k : ℕ, Real.exp (2 * Real.sqrt (k + 2)) - Real.exp (2 * Real.sqrt (k + 1)) ≤
      sqrtExpWeight (k + 1) := by
    intro k
    obtain ⟨c, hc, heq⟩ := mvt_exp_two_sqrt (a := (k + 1 : ℝ)) (b := (k + 2 : ℝ))
      (by positivity) (by linarith)
    have hsub : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
    rw [hsub, mul_one] at heq
    have hmono := sqrtExpWeight_fun_mono (by linarith [hc.1]) hc.2.le
    have hcast : sqrtExpWeight (k + 1) =
        Real.exp (2 * Real.sqrt (k + 2)) / Real.sqrt (k + 2) := by
      rw [sqrtExpWeight_def]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [heq, hcast]
    exact hmono
  have hcast_exp : ∀ k : ℕ,
      Real.exp (2 * Real.sqrt ((k : ℝ) + 2)) - Real.exp (2 * Real.sqrt ((k : ℝ) + 1)) =
      Real.exp (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) -
        Real.exp (2 * Real.sqrt ((k : ℝ) + 1)) := fun k ↦ by
    push_cast
    ring_nf
  have hsum_low : Real.exp (2 * Real.sqrt (n + 1)) - Real.exp 2 ≤ sqrtExpSum n := by
    calc Real.exp (2 * Real.sqrt (n + 1)) - Real.exp 2
        = ∑ k ∈ Finset.range n,
            (Real.exp (2 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) -
              Real.exp (2 * Real.sqrt ((k : ℝ) + 1))) := by
            rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.exp (2 * Real.sqrt (k + 1))) n]
            simp
      _ = ∑ k ∈ Finset.range n,
            (Real.exp (2 * Real.sqrt (k + 2)) - Real.exp (2 * Real.sqrt (k + 1))) :=
            Finset.sum_congr rfl fun k _ ↦ (hcast_exp k).symm
      _ ≤ ∑ k ∈ Finset.range n, sqrtExpWeight (k + 1) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ ≤ sqrtExpWeight 0 + ∑ k ∈ Finset.range n, sqrtExpWeight (k + 1) :=
            le_add_of_nonneg_left (sqrtExpWeight_pos 0).le
      _ = sqrtExpSum n := by
            rw [sqrtExpSum_def, Finset.sum_range_succ']
            ring
  have hexp_ge : 2 * Real.exp 2 ≤ Real.exp (2 * Real.sqrt (n + 1)) := by
    have hsq : 2 * Real.sqrt (n + 1) ≥ 2 + 4 / 5 := by
      have h2 : (2 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have h49 : (7 / 5 : ℝ) ^ 2 ≤ 2 := by norm_num
      have hsq2 : (7 / 5 : ℝ) ≤ Real.sqrt (n + 1) := Real.le_sqrt_of_sq_le (h49.trans h2)
      linarith
    have h1 : 2 * Real.exp 2 ≤ Real.exp (2 + 4 / 5) := by
      rw [Real.exp_add]
      have hsum3 := Real.sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two] at hsum3
      norm_num at hsum3
      nlinarith [Real.exp_pos 2]
    exact h1.trans (Real.exp_le_exp.2 hsq)
  linarith

private lemma pairPropC_of_isProbabilityMatrix_app {B : ℕ → ℕ → 𝕜} (hB : IsProbabilityMatrix B) :
    PairPropC (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) B := by
  refine ⟨B, hB.lowerTriangular, hB.lowerTriangular.triMatrixMul_id_right, ?_⟩
  refine (hasRowSumBounded_iff_of_isLowerTriangular hB.lowerTriangular).2 ⟨1, fun n ↦ ?_⟩
  exact (hB.sum_norm_eq_one n).le

/-- `(Id, M_f)` satisfies the `(BE)`-property for `f(x) = e^{2√x}/√x` (Section 6). -/
theorem satisfiesBEProperty_idMatrix_sqrtExpMatrix :
    SatisfiesBEProperty (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) sqrtExpMatrix := by
  refine satisfiesBEProperty_of_pairProp isProbabilityMatrix_idMatrix
    isProbabilityMatrix_sqrtExpMatrix ?_
    (pairPropC_of_isProbabilityMatrix_app isProbabilityMatrix_sqrtExpMatrix) ?_
  · have hbound : ∀ᶠ n : ℕ in atTop,
        ‖(sqrtExpMatrix (𝕜 := 𝕜) n 0 : 𝕜)‖ ≤ 2 * Real.exp 2 * (Real.sqrt (n + 1))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hS := sqrtExpSum_ge_of_pos hn
      have hsq_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by positivity)
      rw [sqrtExpMatrix_def, ite_eq_left (Nat.zero_le n), RCLike.norm_ofReal,
        abs_of_pos (div_pos (sqrtExpWeight_pos 0) (sqrtExpSum_pos n))]
      have hw0 : sqrtExpWeight 0 = Real.exp 2 := by simp [sqrtExpWeight_def]
      rw [hw0, div_le_iff₀ (sqrtExpSum_pos n)]
      have hexp_ge : 1 ≤ Real.exp (2 * Real.sqrt (n + 1)) / Real.sqrt (n + 1) := by
        rw [one_le_div hsq_pos]
        have hsq_ge : 1 ≤ Real.sqrt (n + 1) := Real.one_le_sqrt.2 (by linarith)
        calc Real.sqrt (n + 1) ≤ 2 * Real.sqrt (n + 1) := by linarith
          _ ≤ Real.exp (2 * Real.sqrt (n + 1)) :=
              (Real.add_one_le_exp _).trans' (by linarith)
      calc Real.exp 2
          = (2 * Real.exp 2) * (1 / 2) := by ring
        _ ≤ (2 * Real.exp 2) * ((1 / 2) *
              (Real.exp (2 * Real.sqrt (n + 1)) / Real.sqrt (n + 1))) := by
              refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * Real.exp 2 * (Real.sqrt (n + 1))⁻¹) *
              ((1 / 2) * Real.exp (2 * Real.sqrt (n + 1))) := by ring
        _ ≤ (2 * Real.exp 2 * (Real.sqrt (n + 1))⁻¹) * sqrtExpSum n :=
              mul_le_mul_of_nonneg_left hS (by positivity)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (α := ℝ) (β := ℕ) tendsto_const_nhds
        (by simpa only [mul_zero] using hsqrt_tend.const_mul (2 * Real.exp 2))
        (Eventually.of_forall fun n ↦ norm_nonneg _) hbound)
  · have hBtri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul (sqrtExpMatrix : ℕ → ℕ → 𝕜) diffMatrix) :=
      isLowerTriangularMatrix_diffMatrix.triMatrixMul _
    refine ⟨_, hBtri, hBtri.triMatrixMul_id_right,
      (hasRowSumTendstoZero_iff_of_isLowerTriangular hBtri).2 ?_⟩
    have hrow_eq : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        ‖SequenceSpace.triMatrixMul (sqrtExpMatrix : ℕ → ℕ → 𝕜) diffMatrix n k‖ =
        (2 * sqrtExpWeight n - sqrtExpWeight 0) / sqrtExpSum n := by
      intro n
      have hterm : ∀ k ∈ Finset.range (n + 1),
          ‖SequenceSpace.triMatrixMul (sqrtExpMatrix : ℕ → ℕ → 𝕜) diffMatrix n k‖ =
          if k < n then (sqrtExpWeight (k + 1) - sqrtExpWeight k) / sqrtExpSum n
          else sqrtExpWeight n / sqrtExpSum n := by
        intro k hk
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        rw [SequenceSpace.triMatrixMul_apply]
        by_cases hlt : k < n
        · rw [ite_eq_left hlt, sum_range_succ_eq_two n k hlt _ _ fun j _ hjk hjk1 ↦ by
            simp [diffMatrix_apply, hjk.symm, hjk1]]
          simp only [sqrtExpMatrix_def, hkn, ↓reduceIte, show k + 1 ≤ n from hlt,
            diffMatrix_apply, show ¬ (k = k + 1) by omega, mul_one, mul_neg_one,
            ← sub_eq_add_neg, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
          have hsub : sqrtExpWeight k / sqrtExpSum n - sqrtExpWeight (k + 1) / sqrtExpSum n =
              (sqrtExpWeight k - sqrtExpWeight (k + 1)) / sqrtExpSum n := by ring
          rw [hsub, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.2 (sqrtExpWeight_monotone (Nat.le_succ k))) (sqrtExpSum_pos n).le)]
          ring
        · have heq : k = n := by omega
          subst heq
          rw [ite_eq_right (lt_irrefl k), Finset.sum_eq_single k]
          · simp only [sqrtExpMatrix_def, le_refl, ↓reduceIte, diffMatrix_apply,
              mul_one, RCLike.norm_ofReal]
            exact abs_of_pos (div_pos (sqrtExpWeight_pos k) (sqrtExpSum_pos k))
          · intro j hj hjk
            have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
            simp [diffMatrix_apply, hjk.symm, show ¬ (j = k + 1) by omega]
          · intro hk'; exact (hk' (Finset.mem_range.2 (Nat.lt_succ_self k))).elim
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, ite_eq_right (lt_irrefl n)]
      have hcongr : ∑ k ∈ Finset.range n,
          (if k < n then (sqrtExpWeight (k + 1) - sqrtExpWeight k) / sqrtExpSum n
            else sqrtExpWeight n / sqrtExpSum n) =
          (∑ k ∈ Finset.range n, (sqrtExpWeight (k + 1) - sqrtExpWeight k)) / sqrtExpSum n := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.1 hk)]
      rw [hcongr, Finset.sum_range_sub sqrtExpWeight n]
      ring
    simp_rw [hrow_eq]
    have hbound : ∀ᶠ n : ℕ in atTop,
        (2 * sqrtExpWeight n - sqrtExpWeight 0) / sqrtExpSum n ≤
          4 * (Real.sqrt (n + 1))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hS := sqrtExpSum_ge_of_pos hn
      have hsq_pos : 0 < Real.sqrt (n + 1) :=
        Real.sqrt_pos.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hle2 : (2 * sqrtExpWeight n - sqrtExpWeight 0) / sqrtExpSum n ≤
          2 * (sqrtExpWeight n / sqrtExpSum n) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right (by linarith [(sqrtExpWeight_pos 0).le])
          (sqrtExpSum_pos n).le
      refine hle2.trans ?_
      rw [sqrtExpWeight_def, div_div, mul_div_assoc',
        div_le_iff₀ (mul_pos hsq_pos (sqrtExpSum_pos n))]
      calc 2 * Real.exp (2 * Real.sqrt (n + 1))
          = (4 * (Real.sqrt (n + 1))⁻¹) *
              (Real.sqrt (n + 1) * ((1 / 2) * Real.exp (2 * Real.sqrt (n + 1)))) := by
              field_simp
              norm_num
        _ ≤ (4 * (Real.sqrt (n + 1))⁻¹) * (Real.sqrt (n + 1) * sqrtExpSum n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hsq_pos.le) (by positivity)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (α := ℝ) (β := ℕ) tendsto_const_nhds
      (by simpa only [mul_zero] using hsqrt_tend.const_mul 4)
      (Eventually.of_forall fun n ↦
        div_nonneg (by linarith [sqrtExpWeight_monotone (Nat.zero_le n),
          (sqrtExpWeight_pos n).le]) (sqrtExpSum_pos n).le)
      hbound

/-- `(M_f, M_0)` satisfies the `(BE)`-property for `f(x) = e^{2√x}/√x` (Section 6). -/
theorem satisfiesBEProperty_sqrtExpMatrix_cesaroMatrix :
    SatisfiesBEProperty (sqrtExpMatrix : ℕ → ℕ → 𝕜) cesaroMatrix := by
  refine satisfiesBEProperty_of_pairProp isProbabilityMatrix_sqrtExpMatrix
    isProbabilityMatrix_cesaroMatrix ?_ ?_ ?_
  · have hbound : ∀ n : ℕ, ‖(cesaroMatrix (𝕜 := 𝕜) n 0 : 𝕜)‖ ≤ (n + 1 : ℝ)⁻¹ := fun n ↦ by
      have hinv : (((n : 𝕜) + 1)⁻¹) = ((((n : ℝ) + 1)⁻¹ : ℝ) : 𝕜) := by simp
      rw [cesaroMatrix_apply, ite_eq_left (Nat.zero_le n), hinv, RCLike.norm_ofReal,
        abs_of_pos (by positivity)]
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun n ↦ norm_nonneg _) hbound)
  · rw [← powerMatrix_zero_eq_cesaroMatrix (𝕜 := 𝕜)]
    have hAtri := isTriangleMatrix_sqrtExpMatrix (𝕜 := 𝕜)
    have hBtri := ((SequenceSpace.isTriangleMatrix_def _).1
      (isTriangleMatrix_powerMatrix (𝕜 := 𝕜) 0)).1
    rw [pairPropC_iff_triMatrixMul_triMatrixInv hAtri hBtri]
    have hCTri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) 0)
          (SequenceSpace.triMatrixInv sqrtExpMatrix)) :=
      ((SequenceSpace.isTriangleMatrix_def _).1
        hAtri.triMatrixInv_isTriangleMatrix).1.triMatrixMul _
    rw [hasRowSumBounded_iff_of_isLowerTriangular hCTri]
    refine ⟨1, fun n ↦ ?_⟩
    have hind : ∀ m : ℕ, (∑ k ∈ Finset.range m,
          (sqrtExpSum k / sqrtExpWeight k - sqrtExpSum k / sqrtExpWeight (k + 1))) +
        sqrtExpSum m / sqrtExpWeight m =
        sqrtExpSum 0 / sqrtExpWeight 0 +
          ∑ k ∈ Finset.range m, (sqrtExpSum (k + 1) - sqrtExpSum k) / sqrtExpWeight (k + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [div_eq_mul_inv] at ih ⊢
        linear_combination ih
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ‖SequenceSpace.triMatrixMul (powerMatrix (𝕜 := 𝕜) 0)
          (SequenceSpace.triMatrixInv sqrtExpMatrix) n k‖ =
        if k < n then
          (sqrtExpSum k / (n + 1 : ℝ)) * ((sqrtExpWeight k)⁻¹ - (sqrtExpWeight (k + 1))⁻¹)
        else (sqrtExpSum n / (n + 1 : ℝ)) * (sqrtExpWeight n)⁻¹ := by
      intro k hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      rw [show (sqrtExpMatrix : ℕ → ℕ → 𝕜) = weightedProbMatrix sqrtExpWeight from rfl,
        powerMatrix_zero_eq_weightedProbMatrix,
        triMatrixMul_weightedProbMatrix_inv (𝕜 := 𝕜) (fun _ ↦ one_pos) sqrtExpWeight_pos n k,
        weightedSum_const_one,
        show weightedSum sqrtExpWeight = sqrtExpSum from rfl]
      by_cases hlt : k < n
      · rw [ite_eq_left hlt, ite_eq_left hlt, RCLike.norm_ofReal]
        have heq : (sqrtExpSum k / (n + 1 : ℝ)) *
            (1 / sqrtExpWeight k - 1 / sqrtExpWeight (k + 1)) =
            (sqrtExpSum k / (n + 1 : ℝ)) * ((sqrtExpWeight k)⁻¹ - (sqrtExpWeight (k + 1))⁻¹) := by
          simp only [one_div]
        rw [heq, abs_of_nonneg (mul_nonneg (div_nonneg (sqrtExpSum_pos k).le (by positivity))
          (sub_nonneg.2
            (inv_anti₀ (sqrtExpWeight_pos k) (sqrtExpWeight_monotone (Nat.le_succ k)))))]
      · have heq : k = n := by omega
        subst heq
        rw [ite_eq_right (lt_irrefl k), ite_eq_right (lt_irrefl k), ite_eq_left rfl,
          RCLike.norm_ofReal]
        simp only [one_div]
        exact abs_of_pos (mul_pos (div_pos (sqrtExpSum_pos k) (by positivity))
          (inv_pos.2 (sqrtExpWeight_pos k)))
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, ite_eq_right (lt_irrefl n)]
    have hsplit : (∑ k ∈ Finset.range n,
        if k < n then
          (sqrtExpSum k / (n + 1 : ℝ)) *
            ((sqrtExpWeight k)⁻¹ - (sqrtExpWeight (k + 1))⁻¹)
        else (sqrtExpSum n / (n + 1 : ℝ)) * (sqrtExpWeight n)⁻¹) +
        (sqrtExpSum n / (n + 1 : ℝ)) * (sqrtExpWeight n)⁻¹ =
        (sqrtExpSum 0 / sqrtExpWeight 0 +
          ∑ k ∈ Finset.range n, (sqrtExpSum (k + 1) - sqrtExpSum k) / sqrtExpWeight (k + 1)) /
          (n + 1 : ℝ) := by
      have hcongr : ∑ k ∈ Finset.range n,
          (if k < n then (sqrtExpSum k / (n + 1 : ℝ)) *
            ((sqrtExpWeight k)⁻¹ - (sqrtExpWeight (k + 1))⁻¹)
          else (sqrtExpSum n / (n + 1 : ℝ)) * (sqrtExpWeight n)⁻¹) =
          (∑ k ∈ Finset.range n,
            (sqrtExpSum k / sqrtExpWeight k - sqrtExpSum k / sqrtExpWeight (k + 1))) /
            (n + 1 : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left (Finset.mem_range.1 hk)]
        ring
      rw [hcongr, div_mul_eq_mul_div, ← add_div]
      congr 1
      have h := hind n
      simp only [div_eq_mul_inv] at h ⊢
      exact h
    rw [hsplit]
    have h0 : sqrtExpSum 0 / sqrtExpWeight 0 = 1 := by
      rw [sqrtExpSum_zero, sqrtExpWeight_def]
      simp
    have htel : ∑ k ∈ Finset.range n,
        (sqrtExpSum (k + 1) - sqrtExpSum k) / sqrtExpWeight (k + 1) = n := by
      have h1 : ∀ k : ℕ,
          (sqrtExpSum (k + 1) - sqrtExpSum k) / sqrtExpWeight (k + 1) = 1 := fun k ↦ by
        rw [sqrtExpSum_succ, add_sub_cancel_left, div_self (sqrtExpWeight_pos (k + 1)).ne']
      simp [h1]
    rw [h0, htel, add_comm]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [div_self hn1]
  · have hBtri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix) :=
      isLowerTriangularMatrix_diffMatrix.triMatrixMul _
    have hCTri : SequenceSpace.IsLowerTriangularMatrix
        (SequenceSpace.triMatrixMul
          (SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix)
          (SequenceSpace.triMatrixInv sqrtExpMatrix)) :=
      ((SequenceSpace.isTriangleMatrix_def _).1
        (isTriangleMatrix_sqrtExpMatrix (𝕜 := 𝕜)).triMatrixInv_isTriangleMatrix).1.triMatrixMul _
    rw [pairProp3C_iff_triMatrixMul_triMatrixInv (isTriangleMatrix_sqrtExpMatrix (𝕜 := 𝕜)) hBtri,
      hasRowSumTendstoZero_iff_of_isLowerTriangular hCTri]
    have hbound : ∀ᶠ n : ℕ in atTop,
        ∑ k ∈ Finset.range (n + 1),
          ‖SequenceSpace.triMatrixMul
            (SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix)
            (SequenceSpace.triMatrixInv sqrtExpMatrix) n k‖ ≤
        4 * (Real.sqrt (n + 1))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hmul_eq : ∀ k : ℕ,
          SequenceSpace.triMatrixMul
            (SequenceSpace.triMatrixMul (cesaroMatrix : ℕ → ℕ → 𝕜) diffMatrix)
            (SequenceSpace.triMatrixInv sqrtExpMatrix) (m + 1) k =
          (((m + 2 : ℝ)⁻¹ : ℝ) : 𝕜) *
            SequenceSpace.triMatrixInv (sqrtExpMatrix : ℕ → ℕ → 𝕜) (m + 1) k := by
        intro k
        rw [SequenceSpace.triMatrixMul_apply, Finset.sum_eq_single (m + 1)]
        · rw [triMatrixMul_cesaroMatrix_diffMatrix, ite_eq_left rfl]
          push_cast
          ring
        · intro j _ hjm
          rw [triMatrixMul_cesaroMatrix_diffMatrix, ite_eq_right hjm, zero_mul]
        · intro hm'; exact (hm' (Finset.mem_range.2 (Nat.lt_succ_self (m + 1)))).elim
      simp_rw [hmul_eq, norm_mul, ← Finset.mul_sum, triMatrixInv_sqrtExpMatrix_eq]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hz : ∑ i ∈ Finset.range m,
          ‖weightedProbInv (𝕜 := 𝕜) sqrtExpWeight (m + 1) i‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have him : i < m := Finset.mem_range.1 hi
          simp [weightedProbInv_def, show i ≠ m + 1 by omega, show m ≠ i by omega]
      rw [hz, zero_add]
      have h1 : ‖weightedProbInv (𝕜 := 𝕜) sqrtExpWeight (m + 1) m‖ =
          sqrtExpSum m / sqrtExpWeight (m + 1) := by
        simp only [weightedProbInv_def, show m ≠ m + 1 by omega, ↓reduceIte, RCLike.norm_ofReal,
          abs_neg]
        exact abs_of_pos (div_pos (sqrtExpSum_pos m) (sqrtExpWeight_pos (m + 1)))
      have h2 : ‖weightedProbInv (𝕜 := 𝕜) sqrtExpWeight (m + 1) (m + 1)‖ =
          sqrtExpSum (m + 1) / sqrtExpWeight (m + 1) := by
        simp only [weightedProbInv_def, ↓reduceIte, RCLike.norm_ofReal]
        exact abs_of_pos (div_pos (sqrtExpSum_pos (m + 1)) (sqrtExpWeight_pos (m + 1)))
      have hnorm_coef : ‖(((m + 2 : ℝ)⁻¹ : ℝ) : 𝕜)‖ = (m + 2 : ℝ)⁻¹ := by
        rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
      rw [h1, h2, hnorm_coef]
      have hSm_le : sqrtExpSum m ≤ sqrtExpSum (m + 1) := by
        rw [sqrtExpSum_succ]
        exact le_add_of_nonneg_right (sqrtExpWeight_pos (m + 1)).le
      have hcast_sq : Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) = Real.sqrt ((m : ℝ) + 2) := by
        push_cast
        ring_nf
      have hratio : sqrtExpSum (m + 1) / sqrtExpWeight (m + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 2) := by
        have hup := sqrtExpSum_le (m + 1)
        have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
        rw [hcast_sq] at hup
        rw [sqrtExpWeight_def, div_div_eq_mul_div, div_le_iff₀ (Real.exp_pos _), hcast_sq]
        calc sqrtExpSum (m + 1) * Real.sqrt ((m : ℝ) + 2)
            ≤ (2 * Real.exp (2 * Real.sqrt ((m : ℝ) + 2))) * Real.sqrt ((m : ℝ) + 2) :=
                mul_le_mul_of_nonneg_right hup hsq_pos.le
          _ = 2 * Real.sqrt ((m : ℝ) + 2) * Real.exp (2 * Real.sqrt ((m : ℝ) + 2)) := by ring
      rw [hcast_sq]
      calc ((m : ℝ) + 2)⁻¹ * (sqrtExpSum m / sqrtExpWeight (m + 1) +
            sqrtExpSum (m + 1) / sqrtExpWeight (m + 1))
          ≤ ((m : ℝ) + 2)⁻¹ * (4 * Real.sqrt ((m : ℝ) + 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [div_le_div_of_nonneg_right hSm_le (sqrtExpWeight_pos (m + 1)).le]
        _ = 4 * (Real.sqrt ((m : ℝ) + 2))⁻¹ := by
              have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
              have hm2_eq : ((m : ℝ) + 2) =
                  Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) :=
                (Real.mul_self_sqrt (by positivity)).symm
              calc ((m : ℝ) + 2)⁻¹ * (4 * Real.sqrt ((m : ℝ) + 2))
                  = (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2))⁻¹ *
                      (4 * Real.sqrt ((m : ℝ) + 2)) := by rw [← hm2_eq]
                _ = 4 * (Real.sqrt ((m : ℝ) + 2))⁻¹ := by
                      rw [mul_inv]
                      linear_combination 4 * (Real.sqrt ((m : ℝ) + 2))⁻¹ *
                        inv_mul_cancel₀ hsq_pos.ne'
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (α := ℝ) (β := ℕ) tendsto_const_nhds
      (by simpa only [mul_zero] using hsqrt_tend.const_mul 4)
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _) hbound

end SubexponentialWeight

section BenchmarkWitness

/-- Benchmark instantiation of `satisfiesBEProperty_idMatrix_cesaroMatrix` on the nontrivial
Hilbert space `EuclideanSpace ℝ (Fin 2)` for the identity operator: `Id` is power-bounded and hence
Cesàro mean ergodic. -/
theorem cesaro_ergodic_id_euclideanFinTwo :
    IsOpMatrixErgodic (cesaroMatrix : ℕ → ℕ → ℝ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have : ReflexiveSpace ℝ (EuclideanSpace ℝ (Fin 2)) := ReflexiveSpace.of_innerProductSpace
  refine satisfiesBEProperty_idMatrix_cesaroMatrix (𝕜 := ℝ)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ?_
  rw [isOpMatrixBounded_idMatrix_iff]
  refine ⟨1, Set.forall_mem_range.2 fun n ↦ ?_⟩
  rw [← ContinuousLinearMap.one_def, one_pow, norm_one]

end BenchmarkWitness

end SectionSixResults

end Papers.arxiv_2605_25684
