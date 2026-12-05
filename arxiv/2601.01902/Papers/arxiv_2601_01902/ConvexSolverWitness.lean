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

public import Papers.arxiv_2601_01902.ADMM

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witness for Section 3.2 Convex Solvers

Concrete non-vacuity witness on `N = 4`, `R = 1`, `lam = 1`, `M = 10` connecting the Section 3.2
first-order and standard ADMM solvers (`pgStep`, `nagStep`, `admmStep`) to `witnessOptimalStencil`
and `spectral_qp_witness_four_one` (`\eqref{eq:full-qP}`–`\eqref{eq:kkt}`).

## Main results

* `Papers.arxiv_2601_01902.convex_solvers_witness_four_one`.

## Source correspondence

* Section 3.2 (`sec:learning`, `main_inline_references.tex:394-435`):
  `convex_solvers_witness_four_one`.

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

private lemma nonneg_of_quad_poly_nonneg {a c M : ℝ} (hM : 0 < M)
    (hquad : ∀ t ∈ Set.Icc (0 : ℝ) M, 0 ≤ t * a + t ^ 2 * c) : 0 ≤ a := by
  by_contra ha_neg; push Not at ha_neg
  let t : ℝ := min M ((-a) / (2 * (|c| + 1)))
  have ht_pos : 0 < t := lt_min hM (div_pos (neg_pos.mpr ha_neg) (by positivity))
  have h1 := hquad t ⟨ht_pos.le, min_le_left _ _⟩
  have h2 : 0 ≤ a + t * c := nonneg_of_mul_nonneg_left (by nlinarith) ht_pos
  have htc : t * |c| ≤ (-a) / 2 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_right M ((-a) / (2 * (|c| + 1)))) (abs_nonneg c)
    have hfrac : (-a) / (2 * (|c| + 1)) * |c| ≤ (-a) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [neg_pos.mpr ha_neg]
    exact hle.trans hfrac
  have hle_abs : t * c ≤ t * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) ht_pos.le; linarith

end PrivateHelpers

/-- Intended-domain non-vacuity witness on `N = 4`, `R = 1`, `lam = 1`, `M = 10` connecting the
Section 3.2 solvers (`pgStep`, `nagStep`, `admmStep`) directly to `witnessOptimalStencil` and
`spectral_qp_witness_four_one` (`\eqref{eq:full-qP}`–`\eqref{eq:kkt}`). -/
theorem convex_solvers_witness_four_one :
    let E : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ 0) (gridPoint 4 4 i)
    let H : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) (gridPoint 4 4 i)
    let dE : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (H s)
    let dH : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (E s)
    let A := designMatrix 1 E H
    let b := targetVec dE dH
    let L := lsSmoothConst A 1
    let α := 1 / L
    0 < L ∧ 0 < α ∧ α * L = 1 ∧ 0 ≤ 1 - α * 1 ∧ 1 - α * 1 < 1 ∧
      pgStep A b 0 1 α witnessOptimalStencil = witnessOptimalStencil ∧
      (∀ k : ℕ, nagStep A b 0 1 α k witnessOptimalStencil witnessOptimalStencil =
        witnessOptimalStencil) ∧
      admmStep A b 0 1 1 10 (witnessOptimalStencil, witnessOptimalStencil, 0) =
        (witnessOptimalStencil, witnessOptimalStencil, 0) := by
  intro E H dE dH A b L α
  obtain ⟨_, _, _, _, hw_feas, hw_qp_min, _⟩ := spectral_qp_witness_four_one
  have hw_feas' := mem_qpFeasibleSet.mp hw_feas
  have hL_pos : 0 < L := by dsimp only [L]; rw [lsSmoothConst_def]; positivity
  have hα_pos : 0 < α := div_pos one_pos hL_pos
  have hαL : α * L = 1 := by dsimp only [α]; exact div_mul_cancel₀ 1 hL_pos.ne'
  have hcontr : 0 ≤ 1 - α * 1 ∧ 1 - α * 1 < 1 := one_sub_mul_lt_one A one_pos hα_pos hαL.le
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hw_int : ∀ ℓ : StencilIdx 1, |witnessOptimalStencil ℓ| ≤ 1 := by
    intro ℓ; rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;>
      simp only [witnessOptimalStencil_apply, coe_stencilNegNat, coe_stencilZero,
        coe_stencilOfNat, Int.cast_neg, Int.cast_one, Int.cast_zero, Nat.cast_one, mul_neg,
        mul_one, mul_zero, abs_neg, abs_zero]
    · rw [abs_of_nonneg (by positivity)]; linarith
    · norm_num
    · rw [abs_of_nonneg (by positivity)]; linarith
  have hw_eq_min : IsMinOn (lsObj A b 1) (eqFeasibleSet 1 0) witnessOptimalStencil := by
    intro w hw
    let a := lsGrad A b 1 witnessOptimalStencil ⬝ᵥ (w - witnessOptimalStencil)
    let c := (1 / 2 : ℝ) *
        ((A *ᵥ (w - witnessOptimalStencil)) ⬝ᵥ (A *ᵥ (w - witnessOptimalStencil))) +
      (1 / 2 : ℝ) * ((w - witnessOptimalStencil) ⬝ᵥ (w - witnessOptimalStencil))
    let Mdiff : ℝ := ∑ ℓ : StencilIdx 1, |w ℓ - witnessOptimalStencil ℓ|
    have hMdiff_nn : 0 ≤ Mdiff := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdiff_le : ∀ ℓ : StencilIdx 1, |w ℓ - witnessOptimalStencil ℓ| ≤ Mdiff := fun ℓ ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j - witnessOptimalStencil j))
        (Finset.mem_univ ℓ)
    have ha_nn : 0 ≤ a := by
      have hM_pos : 0 < min 1 (9 / (Mdiff + 1)) :=
        lt_min zero_lt_one (div_pos (by norm_num) (by positivity))
      refine nonneg_of_quad_poly_nonneg (a := a) (c := c) hM_pos fun t ht ↦ ?_
      let v := (1 - t) • witnessOptimalStencil + t • w
      have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
      have htm : t * Mdiff ≤ 9 := by
        have hle : t ≤ 9 / (Mdiff + 1) := ht.2.trans (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_right hle hMdiff_nn
        have hfrac : 9 / (Mdiff + 1) * Mdiff ≤ 9 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        exact hmul.trans hfrac
      have hv_eq : v ∈ eqFeasibleSet 1 0 :=
        convex_eqFeasibleSet 1 0 hw_feas'.1 hw (sub_nonneg.mpr ht1) ht.1 (by ring)
      have hv_box : v ∈ boxSet 1 10 := by
        rw [mem_boxSet_iff_abs_le]; intro ℓ
        have hvℓ : v ℓ = witnessOptimalStencil ℓ + t * (w ℓ - witnessOptimalStencil ℓ) := by
          simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hvℓ]
        calc |witnessOptimalStencil ℓ + t * (w ℓ - witnessOptimalStencil ℓ)|
            ≤ |witnessOptimalStencil ℓ| + |t * (w ℓ - witnessOptimalStencil ℓ)| := abs_add_le _ _
          _ = |witnessOptimalStencil ℓ| + t * |w ℓ - witnessOptimalStencil ℓ| := by
              rw [abs_mul, abs_of_nonneg ht.1]
          _ ≤ 1 + t * Mdiff := add_le_add (hw_int ℓ) (mul_le_mul_of_nonneg_left (hdiff_le ℓ) ht.1)
          _ ≤ 10 := by linarith
      have hle := hw_qp_min v (mem_qpFeasibleSet.mpr ⟨hv_eq, hv_box⟩)
      have hv_combo : v = witnessOptimalStencil + t • (w - witnessOptimalStencil) := by
        ext ℓ; simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hv_combo, lsObj_add_eq] at hle; have h1 :
          lsGrad A b 1 witnessOptimalStencil ⬝ᵥ (t • (w - witnessOptimalStencil)) = t * a := by
        rw [dotProduct_smul, smul_eq_mul]
      have h2 : (A *ᵥ (t • (w - witnessOptimalStencil))) ⬝ᵥ
            (A *ᵥ (t • (w - witnessOptimalStencil))) =
          t ^ 2 * ((A *ᵥ (w - witnessOptimalStencil)) ⬝ᵥ
            (A *ᵥ (w - witnessOptimalStencil))) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      have h3 : (t • (w - witnessOptimalStencil)) ⬝ᵥ (t • (w - witnessOptimalStencil)) =
          t ^ 2 * ((w - witnessOptimalStencil) ⬝ᵥ (w - witnessOptimalStencil)) := by
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [h1, h2, h3] at hle; dsimp only [c]; linarith
    have hexp := lsObj_add_eq A b 1 witnessOptimalStencil (w - witnessOptimalStencil)
    rw [show witnessOptimalStencil + (w - witnessOptimalStencil) = w by ext ℓ; simp] at hexp
    have hnn1 : 0 ≤ (1 / 2 : ℝ) *
        ((A *ᵥ (w - witnessOptimalStencil)) ⬝ᵥ (A *ᵥ (w - witnessOptimalStencil))) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * ((w - witnessOptimalStencil) ⬝ᵥ (w - witnessOptimalStencil)) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    change lsObj A b 1 witnessOptimalStencil ≤ lsObj A b 1 w; linarith [ha_nn]
  have hpg : pgStep A b 0 1 α witnessOptimalStencil = witnessOptimalStencil :=
    (pgStep_eq_self_iff_isMinOn A b 0 zero_le_one hα_pos witnessOptimalStencil).mpr
      ⟨hw_feas'.1, hw_eq_min⟩
  have hnag : ∀ k : ℕ,
      nagStep A b 0 1 α k witnessOptimalStencil witnessOptimalStencil = witnessOptimalStencil :=
    fun k ↦ (nagStep_self_eq_self_iff_isMinOn A b 0 zero_le_one hα_pos k
      witnessOptimalStencil).mpr ⟨hw_feas'.1, hw_eq_min⟩
  have hadmm_primal :
      admmPrimalUpdate A b 0 1 1 witnessOptimalStencil 0 = witnessOptimalStencil := by
    symm
    refine (isMinOn_admmAugLag_iff_eq_admmPrimalUpdate A b zero_le_one zero_lt_one
      witnessOptimalStencil 0 hw_feas'.1).mp fun w hw ↦ ?_
    change admmAugLag A b 1 1 witnessOptimalStencil 0 witnessOptimalStencil ≤
      admmAugLag A b 1 1 witnessOptimalStencil 0 w
    rw [admmAugLag_apply, admmAugLag_apply]
    have h1 : lsObj A b 1 witnessOptimalStencil ≤ lsObj A b 1 w := hw_eq_min hw
    have h0 : (witnessOptimalStencil - witnessOptimalStencil + 0) ⬝ᵥ
        (witnessOptimalStencil - witnessOptimalStencil + 0) = 0 := by simp
    have h2 : 0 ≤ (1 / 2 : ℝ) * ((w - witnessOptimalStencil + 0) ⬝ᵥ
        (w - witnessOptimalStencil + 0)) := mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
    linarith
  have hadmm : admmStep A b 0 1 1 10 (witnessOptimalStencil, witnessOptimalStencil, 0) =
        (witnessOptimalStencil, witnessOptimalStencil, 0) := by
    rw [admmStep_def]; dsimp only
    rw [hadmm_primal, add_zero, projBox_eq_self_of_mem_boxSet hw_feas'.2, sub_self, add_zero]
  exact ⟨hL_pos, hα_pos, hαL, hcontr.1, hcontr.2, hpg, hnag, hadmm⟩

end Papers.arxiv_2601_01902
