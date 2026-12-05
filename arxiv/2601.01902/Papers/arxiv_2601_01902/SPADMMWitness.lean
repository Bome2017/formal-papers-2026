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

public import Papers.arxiv_2601_01902.SPADMM
public import Papers.arxiv_2601_01902.ConvexSolverWitness

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witness for Section 3.3 SP-ADMM

Concrete Section 3.3 (`alg:sp-admm`) finite-grid non-vacuity witness on `N = 4`, `R = 1`, `L = 4`,
`lam = 2`, `rho = 1`, `alpha = 3 / 2 ∈ (1, 2)`, `M = 10` connecting Algorithm 1 (`spAdmmStep`,
`spAdmmOutput`) directly to `witnessOptimalStencil` via `spObj_eq_lsObj_half_lam`.

## Main results

* `Papers.arxiv_2601_01902.spAdmm_witness_four_one`.

## Source correspondence

* Section 3.3 (`alg:sp-admm`, `main_inline_references.tex:443-505`):
  `spAdmm_witness_four_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open Set
open scoped BigOperators Matrix

section PrivateHelpers

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma stencilIdx_one_cases (ℓ : StencilIdx 1) :
    ℓ = stencilNegNat 1 le_rfl ∨ ℓ = stencilZero ∨ ℓ = stencilOfNat 1 le_rfl := by
  have h1 := stencilIdx_lower_le ℓ; have h2 := stencilIdx_le_upper ℓ
  have hcases : ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
  rcases hcases with hm | h0 | hp
  · exact Or.inl (Subtype.ext (hm.trans (coe_stencilNegNat 1 le_rfl).symm))
  · exact Or.inr (Or.inl (Subtype.ext (h0.trans (coe_stencilZero 1).symm)))
  · exact Or.inr (Or.inr (Subtype.ext (hp.trans (coe_stencilOfNat 1 le_rfl).symm)))

end PrivateHelpers

/-- Intended-domain non-vacuity witness on `N = 4`, `R = 1`, `L = 4`, `lam = 2`, `rho = 1`,
`alpha = 3 / 2 ∈ (1, 2)`, `M = 10` connecting Algorithm 1 (`spAdmmStep`, `spAdmmOutput`) directly
to `witnessOptimalStencil` (`w⋆_ℓ = (2 π / 9) ℓ`) via `spObj_eq_lsObj_half_lam`. -/
theorem spAdmm_witness_four_one :
    let E : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ 0) (gridPoint 4 4 i)
    let H : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) (gridPoint 4 4 i)
    let dE : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (H s)
    let dH : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (E s)
    let A := designMatrix 1 E H
    let b := targetVec dE dH
    let alpha : ℝ := 3 / 2
    let aStar : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi / 9
    (1 < alpha ∧ alpha < 2) ∧ aStar ≠ 0 ∧ skewParamMat 1 *ᵥ aStar = witnessOptimalStencil ∧
      aStar ∈ spBoxSet 1 10 ∧ IsMinOn (spObj A b 2) (spBoxSet 1 10) aStar ∧
      spAdmmStep A b 2 1 alpha 10 (aStar, aStar, 0) = (aStar, aStar, 0) ∧
      ∀ K : ℕ, spAdmmOutput A b 2 (fun _ ↦ 1) alpha 10 aStar 0 K = witnessOptimalStencil := by
  intro E H dE dH A b alpha aStar
  have hpi_pos : 0 < Real.pi := Real.pi_pos; have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have halpha : 1 < alpha ∧ alpha < 2 := by dsimp only [alpha]; norm_num
  have haStar_ne : aStar ≠ 0 := fun h0 ↦ by
    have hev := congrFun h0 0; simp only [aStar, Pi.zero_apply] at hev; linarith
  have hSaStar : skewParamMat 1 *ᵥ aStar = witnessOptimalStencil := funext fun ℓ ↦ by
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl
    · simpa [aStar, witnessOptimalStencil_apply] using skewParamMat_mulVec_stencilNegNat 1 aStar 0
    · simp [witnessOptimalStencil_apply]
    · simpa [aStar, witnessOptimalStencil_apply] using skewParamMat_mulVec_stencilOfNat 1 aStar 0
  have haStar_box : aStar ∈ spBoxSet 1 10 := mem_spBoxSet.mpr fun _ ↦
    ⟨by dsimp [aStar]; linarith, by dsimp [aStar]; linarith⟩
  obtain ⟨_, _, _, _, hw_feas, hw_qp_min, _⟩ := spectral_qp_witness_four_one
  have haStar_min : IsMinOn (spObj A b 2) (spBoxSet 1 10) aStar := by
    have hiff := (isMinOn_spObj_iff_isMinOn_lsObj_half_lam A b 2 (by norm_num : (0 : ℝ) ≤ 10)
      aStar).mpr
    rw [show (2 : ℝ) / 2 = 1 by norm_num, hSaStar] at hiff
    exact (hiff ⟨hw_feas, fun w hw ↦ hw_qp_min w hw⟩).2
  obtain ⟨_, hstep_pos, _, _, _, hpg, _, _⟩ := convex_solvers_witness_four_one
  have hw_eq_min := ((pgStep_eq_self_iff_isMinOn A b 0 zero_le_one hstep_pos
    witnessOptimalStencil).mp hpg).2
  have haStar_glob : ∀ a : Fin 1 → ℝ, spObj A b 2 aStar ≤ spObj A b 2 a := fun a ↦ by
    rw [spObj_eq_lsObj_half_lam, spObj_eq_lsObj_half_lam, show (2 : ℝ) / 2 = 1 by norm_num,
      hSaStar]
    exact hw_eq_min (mem_eqFeasibleSet.mpr (constraintMatrix_mulVec_skewParamMat_mulVec 1 a))
  have hprimal : spPrimalUpdate A b 2 1 aStar 0 = aStar := by
    symm
    refine (isMinOn_spAugLag_iff_eq_spPrimalUpdate A b (by norm_num : (0 : ℝ) < 2 + 1)
      aStar 0 aStar).mp fun a _ ↦ ?_
    change spAugLag A b 2 1 aStar 0 aStar ≤ spAugLag A b 2 1 aStar 0 a
    rw [spAugLag_apply, spAugLag_apply]
    have h1 := haStar_glob a
    have h0 : (aStar - aStar + 0) ⬝ᵥ (aStar - aStar + 0) = 0 := by simp
    have h2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (dotProduct_self_nonneg (a - aStar + 0)); linarith
  have hrel : spRelax alpha aStar aStar = aStar := funext fun j ↦ by simp only [spRelax_apply]; ring
  have hstep : spAdmmStep A b 2 1 alpha 10 (aStar, aStar, 0) = (aStar, aStar, 0) := by
    rw [spAdmmStep_def]; dsimp only
    rw [hprimal, hrel, add_zero, spProjBox_eq_self_of_mem_spBoxSet haStar_box, zero_add, sub_self]
  have hiter : ∀ K : ℕ, spAdmmIter A b 2 (fun _ ↦ 1) alpha 10 aStar 0 K = (aStar, aStar, 0) := by
    intro K; induction K with
    | zero => exact spAdmmIter_zero A b 2 (fun _ ↦ 1) alpha 10 aStar 0
    | succ k ih => rw [spAdmmIter_succ, ih, hstep]
  refine ⟨halpha, haStar_ne, hSaStar, haStar_box, haStar_min, hstep, fun K ↦ ?_⟩
  rw [spAdmmOutput_def, hiter K]; exact hSaStar

end Papers.arxiv_2601_01902
