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

public import Papers.arxiv_2605_25684.Basic

/-!
# Counterexamples for Source Discrepancies (`arXiv:2605.25684v1`)

This module provides compiling counterexamples on canonical sequence spaces (`ℓ_∞` and `c_0`)
for the two statement discrepancies in Section 3 of Daniel Santacreu and Pablo Sevilla-Peris,
*"Transference of ergodic properties of operators via matrix actions"* (`arXiv:2605.25684v1`),
whose repaired forms are formalized in `Papers.arxiv_2605_25684.Basic`.

## Main declarations

* `erratum_cpeb_counterexample`: Counterexample to the unguarded Proposition `cpeb`
  (`SantacreuSevilla_final.tex` lines 255–264) when `A` is not invertible: `A = B = 0` and
  `C = I` satisfy `C A = B` and `PairProp3C A B`, yet `C` fails to map `ℓ_∞` into `c_0`.
* `erratum_pato_counterexample`: Counterexample to `(iv) ⇒ (i)` in Theorem `pato`
  (`SantacreuSevilla_final.tex` lines 364–401) for `ℰ_n x = x_n e_n`: for `A = I` and
  `B_{n,k} = (n + 1)⁻¹/²` (`k ≤ n`), `A⁻¹ ℰ` is `B`-null on `c_0`, yet `(A, B)` fails `(*C)`
  and `(*2C)`.
-/

@[expose] public section

open Filter Topology
open scoped ZeroAtInfty ENNReal

namespace Papers.arxiv_2605_25684

section Counterexamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Counterexample to unguarded Proposition `cpeb`** (`SantacreuSevilla_final.tex` lines 255–264):
with `A = B = 0` and `C = I`, all three matrices are lower triangular, `C A = B`, and `(A, B)`
satisfies `(*3C)` (hence `(*2C)` and `(*C)`), yet `C` fails to map `ℓ_∞` into `c_0`. -/
theorem erratum_cpeb_counterexample :
    let A : ℕ → ℕ → 𝕜 := fun _ _ ↦ 0
    let B : ℕ → ℕ → 𝕜 := fun _ _ ↦ 0
    let C : ℕ → ℕ → 𝕜 := SequenceSpace.idMatrix
    SequenceSpace.IsLowerTriangularMatrix A ∧
      SequenceSpace.IsLowerTriangularMatrix B ∧
      SequenceSpace.IsLowerTriangularMatrix C ∧
      SequenceSpace.triMatrixMul C A = B ∧
      PairProp3C A B ∧
      ¬ SequenceSpace.MemMatrixClass C
          {x | SequenceSpace.MemLInftySeq x} {x | SequenceSpace.MemC0Seq x} := by
  dsimp only
  have h0_tri : SequenceSpace.IsLowerTriangularMatrix (fun _ _ : ℕ ↦ (0 : 𝕜)) :=
    (SequenceSpace.isLowerTriangularMatrix_def _).2 fun _ _ _ ↦ rfl
  refine ⟨h0_tri, h0_tri,
    ((SequenceSpace.isTriangleMatrix_def _).1 (SequenceSpace.isTriangleMatrix_id (𝕜 := 𝕜))).1,
    ?_, ?_, ?_⟩
  · ext n k
    simp [SequenceSpace.triMatrixMul_apply]
  · refine ⟨fun _ _ ↦ 0, h0_tri, ?_, ?_⟩
    · ext n k
      simp [SequenceSpace.triMatrixMul_apply]
    · rw [hasRowSumTendstoZero_iff_of_isLowerTriangular h0_tri]
      simp
  · intro hMem
    have h1 : (SequenceSpace.constOneSeq : ℕ → 𝕜) ∈ {x | SequenceSpace.MemLInftySeq x} :=
      SequenceSpace.memLInftySeq_constOneSeq
    have hc0 : SequenceSpace.matrixTransform (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜)
        (SequenceSpace.constOneSeq : ℕ → 𝕜) ∈ {x | SequenceSpace.MemC0Seq x} :=
      (SequenceSpace.memMatrixClass_iff.1 hMem).2 _ h1
    rw [SequenceSpace.matrixTransform_idMatrix] at hc0
    exact SequenceSpace.not_memC0Seq_constOneSeq hc0

/-- **Counterexample to `(iv) ⇒ (i)` in Theorem `pato`** (`SantacreuSevilla_final.tex`
lines 364–401): for `A = I` and `B_{n, k} = (n + 1)⁻¹/²` (`k ≤ n`), `A` is invertible, `B` is
lower triangular, and `A⁻¹ ℰ` (`ℰ_n x = x_n e_n`) is `B`-null on `c_0`, yet `(A, B)` fails `(*C)`
and `(*2C)`. -/
theorem erratum_pato_counterexample :
    let A : ℕ → ℕ → 𝕜 := SequenceSpace.idMatrix
    let B : ℕ → ℕ → 𝕜 := fun n k ↦
      if k ≤ n then (((Real.sqrt (n + 1))⁻¹ : ℝ) : 𝕜) else 0
    SequenceSpace.IsTriangleMatrix A ∧
      SequenceSpace.IsLowerTriangularMatrix B ∧
      IsMatrixNull B (matrixOpSeq (SequenceSpace.triMatrixInv A) (c0CoordProjCLM (𝕜 := 𝕜))) ∧
      ¬ PairPropC A B ∧
      ¬ PairProp2C A B := by
  dsimp only
  let B : ℕ → ℕ → 𝕜 := fun n k ↦
    if k ≤ n then (((Real.sqrt (n + 1))⁻¹ : ℝ) : 𝕜) else 0
  have hid_tri : SequenceSpace.IsTriangleMatrix (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) :=
    SequenceSpace.isTriangleMatrix_id
  have hid_inv : SequenceSpace.triMatrixInv (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) =
      SequenceSpace.idMatrix := by
    have htri_inv :=
      (SequenceSpace.isTriangleMatrix_def _).1 hid_tri.triMatrixInv_isTriangleMatrix
    calc SequenceSpace.triMatrixInv (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜)
        = SequenceSpace.triMatrixMul
            (SequenceSpace.triMatrixInv (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜))
            SequenceSpace.idMatrix :=
          (htri_inv.1.triMatrixMul_id_right).symm
      _ = SequenceSpace.idMatrix := hid_tri.triMatrixMul_triMatrixInv_left
  have hB_tri : SequenceSpace.IsLowerTriangularMatrix B :=
    (SequenceSpace.isLowerTriangularMatrix_def B).2 fun n k hnk ↦ by
      simp [B, not_le.2 hnk]
  have hNull : IsMatrixNull B
      (matrixOpSeq (SequenceSpace.triMatrixInv (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜))
        (c0CoordProjCLM (𝕜 := 𝕜))) := by
    rw [hid_inv, matrixOpSeq_idMatrix]
    intro x
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖matrixOpSeq B (c0CoordProjCLM (𝕜 := 𝕜)) n x‖ ≤
        ‖x‖ * (Real.sqrt (n + 1))⁻¹ := by
      intro n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn1_pos
      rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
      intro k
      rw [matrixOpSeq_apply, ← ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 k, map_sum]
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply, smul_apply, c0CoordProjCLM_apply,
        smul_eq_mul]
      by_cases hkn : k ≤ n
      · rw [Finset.sum_eq_single k]
        · simp only [B, hkn, ↓reduceIte, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.2 hsq_pos)]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm x k)
            (inv_nonneg.2 hsq_pos.le)
        · intro i _ hik; simp [hik.symm]
        · intro hk; exact (hk (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).elim
      · have hzero : ∑ i ∈ Finset.range (n + 1), B n i * (if k = i then x i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
            simp [show k ≠ i by omega]
        rw [hzero, norm_zero]
        positivity
    have hlim : Tendsto (fun n : ℕ ↦ ‖x‖ * (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [mul_zero] using hsq.const_mul ‖x‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim
  have hNotC : ¬ PairPropC (SequenceSpace.idMatrix : ℕ → ℕ → 𝕜) B := by
    intro hPair
    rw [pairPropC_iff_triMatrixMul_triMatrixInv hid_tri hB_tri,
      hid_inv, hB_tri.triMatrixMul_id_right,
      hasRowSumBounded_iff_of_isLowerTriangular hB_tri] at hPair
    obtain ⟨K, hK⟩ := hPair
    have hrow : ∀ n : ℕ, Real.sqrt (n + 1) ≤ K := fun n ↦ by
      have hn := hK n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 hn1_pos
      have hsum : ∑ i ∈ Finset.range (n + 1), ‖B n i‖ = Real.sqrt (n + 1) := by
        have hcongr : ∑ i ∈ Finset.range (n + 1), ‖B n i‖ =
            ∑ _i ∈ Finset.range (n + 1), (Real.sqrt (n + 1))⁻¹ :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
            simp only [B, hin, ↓reduceIte, RCLike.norm_ofReal,
              abs_of_pos (inv_pos.2 hsq_pos)]
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
        have hn1_eq : (n : ℝ) + 1 = Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
          (Real.mul_self_sqrt hn1_pos.le).symm
        rw [hn1_eq]
        field_simp [hsq_pos.ne']
        rw [Real.sqrt_sq hsq_pos.le]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 htend (K + 1))
    linarith [hrow N, hN N le_rfl]
  exact ⟨hid_tri, hB_tri, hNull, hNotC, fun h2C ↦ hNotC h2C.toPairPropC⟩

end Counterexamples

end Papers.arxiv_2605_25684
