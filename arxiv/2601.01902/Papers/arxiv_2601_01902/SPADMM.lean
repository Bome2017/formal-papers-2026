module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.SPADMMUpdate
public import Papers.arxiv_2601_01902.StencilLearning

/-!
# Structure-Preserving ADMM Equivalence and Uniqueness Bridge

Equivalence and uniqueness results linking the skew-parameterized reduced box-constrained QP
(`\eqref{eq:sp-problem}`) and Algorithm 1 SP-ADMM iterates from
`Papers.arxiv_2601_01902.SPADMMUpdate` to the full constrained QP (`\eqref{eq:full-qP}`) in
`Papers.arxiv_2601_01902.StencilLearning` (Section 3.3 of Victory C. Obieke and Ameh Emmanuel
Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy Data for Maxwell's
Equations*, `arXiv:2601.01902v7`). Finite-grid non-vacuity witnesses are formalized in
`Papers.arxiv_2601_01902.SPADMMWitness`.

## Main results

* Box and QP feasibility equivalence: `skewParamMat_mulVec_mem_boxSet_iff`,
  `skewParamMat_mulVec_mem_qpFeasibleSet_iff`, and `spAdmmOutput_mem_qpFeasibleSet_of_pos`.
* Reduced QP equivalence (`spObj_eq_lsObj_half_lam`, `isMinOn_spObj_iff_isMinOn_lsObj_half_lam`),
  unique solvability (`existsUnique_isMinOn_spObj`), and SP-ADMM fixed-point uniqueness
  (`spAdmmStep_fixedPoint_eq_unique_sp_min`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

section Bridge

/-- For `0 ≤ M`, `S *ᵥ a` lies in `boxSet R M` if and only if `a` lies in `spBoxSet R M`. -/
theorem skewParamMat_mulVec_mem_boxSet_iff {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : Fin R → ℝ) :
    skewParamMat R *ᵥ a ∈ boxSet R M ↔ a ∈ spBoxSet R M := by
  refine ⟨fun h ↦ mem_spBoxSet.mpr fun j ↦ by
    simpa only [skewParamMat_mulVec_stencilOfNat] using
      (mem_boxSet.mp h) (stencilOfNat ((j : ℕ) + 1) j.isLt),
    fun h ↦ mem_boxSet.mpr fun ℓ ↦ ?_⟩
  rcases Int.lt_trichotomy ℓ.1 0 with hneg | hzero | hpos
  · have hnat := stencilIdx_natAbs_le ℓ; let j : Fin R := ⟨ℓ.1.natAbs - 1, by omega⟩
    have hℓ : ℓ = stencilNegNat ((j : ℕ) + 1) j.isLt := by
      ext; simp only [coe_stencilNegNat]; dsimp only [j]; omega
    rw [hℓ, skewParamMat_mulVec_stencilNegNat]
    have hj := mem_spBoxSet.mp h j; exact ⟨by linarith, by linarith⟩
  · have hℓ : ℓ = stencilZero := by ext; exact hzero.trans (coe_stencilZero R).symm
    rw [hℓ, skewParamMat_mulVec_stencilZero]; exact ⟨by linarith, hM⟩
  · have hnat := stencilIdx_natAbs_le ℓ; let j : Fin R := ⟨ℓ.1.natAbs - 1, by omega⟩
    have hℓ : ℓ = stencilOfNat ((j : ℕ) + 1) j.isLt := by
      ext; simp only [coe_stencilOfNat]; dsimp only [j]; omega
    rw [hℓ, skewParamMat_mulVec_stencilOfNat]; exact mem_spBoxSet.mp h j

/-- For `0 ≤ M`, `S *ᵥ a` lies in `qpFeasibleSet R 0 M` if and only if `a ∈ spBoxSet R M`. -/
theorem skewParamMat_mulVec_mem_qpFeasibleSet_iff {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (a : Fin R → ℝ) :
    skewParamMat R *ᵥ a ∈ qpFeasibleSet R 0 M ↔ a ∈ spBoxSet R M := by
  rw [mem_qpFeasibleSet, mem_eqFeasibleSet, constraintMatrix_mulVec_skewParamMat_mulVec,
    eq_self_iff_true, true_and, skewParamMat_mulVec_mem_boxSet_iff hM]

variable {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)

/-- Exact objective equivalence between `\eqref{eq:sp-problem}` with parameter `lam` and
`\eqref{eq:full-qP}` with parameter `lam / 2` (since `‖S a‖₂² = 2 ‖a‖₂²`). -/
theorem spObj_eq_lsObj_half_lam (lam : ℝ) (a : Fin R → ℝ) :
    spObj A b lam a = lsObj A b (lam / 2) (skewParamMat R *ᵥ a) := by
  rw [spObj_apply, lsObj_apply, spDesignMatrix_mulVec, skewParamMat_mulVec_dotProduct_self]; ring

/-- Exact equivalence of minimizers between `\eqref{eq:sp-problem}` on `spBoxSet R M` and
`\eqref{eq:full-qP}` on `qpFeasibleSet R 0 M` with regularization `lam / 2` (`0 ≤ M`). -/
theorem isMinOn_spObj_iff_isMinOn_lsObj_half_lam (lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (a : Fin R → ℝ) :
    (a ∈ spBoxSet R M ∧ IsMinOn (spObj A b lam) (spBoxSet R M) a) ↔
      (skewParamMat R *ᵥ a ∈ qpFeasibleSet R 0 M ∧
        IsMinOn (lsObj A b (lam / 2)) (qpFeasibleSet R 0 M) (skewParamMat R *ᵥ a)) := by
  constructor
  · rintro ⟨ha, hmin⟩
    refine ⟨(skewParamMat_mulVec_mem_qpFeasibleSet_iff hM a).mpr ha, fun w hw ↦ ?_⟩
    obtain ⟨a', rfl⟩ := exists_skewParamMat_mulVec_eq_of_isSkewStencil
      ((mem_eqFeasibleSet_zero_iff_isSkewStencil w).mp (mem_qpFeasibleSet.mp hw).1)
    change lsObj A b (lam / 2) (skewParamMat R *ᵥ a) ≤ lsObj A b (lam / 2) (skewParamMat R *ᵥ a')
    rw [← spObj_eq_lsObj_half_lam, ← spObj_eq_lsObj_half_lam]
    exact hmin ((skewParamMat_mulVec_mem_qpFeasibleSet_iff hM a').mp hw)
  · rintro ⟨hw, hmin⟩
    refine ⟨(skewParamMat_mulVec_mem_qpFeasibleSet_iff hM a).mp hw, fun a' ha' ↦ ?_⟩
    change spObj A b lam a ≤ spObj A b lam a'
    rw [spObj_eq_lsObj_half_lam, spObj_eq_lsObj_half_lam]
    exact hmin ((skewParamMat_mulVec_mem_qpFeasibleSet_iff hM a').mpr ha')

/-- Existence and uniqueness of the optimal positive-side coefficients for `\eqref{eq:sp-problem}`
when `0 < lam` and `0 ≤ M`. -/
theorem existsUnique_isMinOn_spObj {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) :
    ∃! a, a ∈ spBoxSet R M ∧ IsMinOn (spObj A b lam) (spBoxSet R M) a := by
  obtain ⟨wStar, ⟨hwStar, hwMin⟩, hwUniq⟩ := existsUnique_isMinOn_qp_zero A b (half_pos hlam) hM
  obtain ⟨aStar, haStar_eq⟩ := exists_skewParamMat_mulVec_eq_of_isSkewStencil
    ((mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mp (mem_qpFeasibleSet.mp hwStar).1)
  refine ⟨aStar, (isMinOn_spObj_iff_isMinOn_lsObj_half_lam A b lam hM aStar).mpr
    ⟨haStar_eq.symm ▸ hwStar, haStar_eq.symm ▸ fun w hw ↦ hwMin w hw⟩, fun a ha ↦ ?_⟩
  have hwa := (isMinOn_spObj_iff_isMinOn_lsObj_half_lam A b lam hM a).mp ha
  exact skewParamMat_mulVec_injective R
    ((hwUniq _ ⟨hwa.1, fun w hw ↦ hwa.2 hw⟩).trans haStar_eq.symm)

/-- For `1 ≤ K` and `0 ≤ M`, the SP-ADMM output stencil lies in `qpFeasibleSet R 0 M`. -/
theorem spAdmmOutput_mem_qpFeasibleSet_of_pos (lam : ℝ) (rhoSeq : ℕ → ℝ) (alpha : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (z0 u0 : Fin R → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    spAdmmOutput A b lam rhoSeq alpha M z0 u0 K ∈ qpFeasibleSet R 0 M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [spAdmmOutput_def, spAdmmIter_succ, spAdmmStep_snd_fst]
  exact (skewParamMat_mulVec_mem_qpFeasibleSet_iff hM _).mpr (spProjBox_mem_spBoxSet hM _)

/-- Uniqueness identification for over-relaxed SP-ADMM fixed points when `0 < lam`. -/
theorem spAdmmStep_fixedPoint_eq_unique_sp_min {lam rho alpha M : ℝ} (hlam : 0 < lam)
    (hrho : 0 < rho) (halpha : alpha ≠ 0) (hM : 0 ≤ M) {a z u aStar : Fin R → ℝ}
    (hfix : spAdmmStep A b lam rho alpha M (a, z, u) = (a, z, u))
    (haStar : aStar ∈ spBoxSet R M) (hmin : IsMinOn (spObj A b lam) (spBoxSet R M) aStar) :
    a = aStar := by
  obtain ⟨_, ha_box, ha_min, _⟩ := spAdmmStep_fixedPoint_isMinOn A b hlam.le hrho halpha hM hfix
  exact (existsUnique_isMinOn_spObj A b hlam hM).unique ⟨ha_box, ha_min⟩ ⟨haStar, hmin⟩

end Bridge

end Papers.arxiv_2601_01902
