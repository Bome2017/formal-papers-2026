module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11960.InterpolationAndExamples
public import Papers.arxiv_2609_11960.RegularizationEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Intended-Domain Witnesses and Counterexamples for Finite-Data Learning

Constructs concrete, non-degenerate infinite-dimensional Banach-space and Hilbert-space witnesses
together with the Hilbert-space oblique-subspace counterexample for M. Thamban Nair,
*A Finite Data Based Regularization in a Normed Linear Space Setting*
(`FDR.tex`, `arXiv:2609.11960`):

1. **Infinite-dimensional non-Hilbert Banach-space witness on `C(↥(Set.Icc (0 : ℝ) 1), ℝ)`**:
   - Proves `Papers.arxiv_2609_11960.not_finiteDimensional_continuousMap_unitIcc` via linearly
     independent Lagrange–Urysohn basis functions `Papers.arxiv_2609_11960.lagrangeUrysohnTerm`,
     and `Papers.arxiv_2609_11960.unitIcc_continuousMap_not_parallelogram` verifying that the
     supremum norm violates the parallelogram identity.
   - Proves `Papers.arxiv_2609_11960.unitIcc_continuousMap_full_pipeline_witness` (`n = 3`,
     `k = 2 < n`, weights `w = ![1, 2, 1]`, exact datum `ξ = ![0, 0, 1]`, noisy datum
     `ξtilde = ![0, 0, 9/8]`), exhibiting a non-onto and non-injective evaluation operator `phiOp`,
     spanning biorthogonal pair `(ψ, h)`, non-diagonal `2 × 2` positive definite Gram matrix
     `[[2, 1], [1, 3]]`, exact and regularized coefficients/solutions, `δ ^ (2 / 3 : ℝ)` noisy
     error bounds, and the dual Tikhonov normal equation `regSol_dual_tikhonov_eq`.
2. **Concrete $L^2(\Omega)$ subset-integral and continuous-kernel witnesses (Section 2 to 3–6)**:
   - Proves `Papers.arxiv_2609_11960.not_finiteDimensional_lp_unitClosedBall` showing that
     `Lp ℝ 2 (volume.restrict Ω)` on `Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)`
     is infinite-dimensional.
   - Proves `Papers.arxiv_2609_11960.subsetIntegralFunctional_two_linearIndependent_witness` for
     the two half-interval subset-integral functionals from Section 2 Example 3
     (`subsetIntegralFunctional`), establishing linear independence, surjectivity of `phiEvalMap`,
     an explicit biorthogonal indicator-function pair in `Lp ℝ 2 (volume.restrict Ω)`, unique span
     interpolation (`existsUnique_span_eval_eq`), Moore–Penrose agreement
     (`generalizedSol_eq_moorePenrose`), and the dual Tikhonov equation (`regSol_dual_tikhonov_eq`),
     together with
     `Papers.arxiv_2609_11960.subsetIntegralFunctional_two_orthonormal_tikhonov_witness`
     establishing the orthonormal Riesz identification (`regSol_eq_tikhonovOp_of_riesz`).
   - Proves `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_two_pipeline_witness` for a
     rank-two continuous-kernel operator (`continuousKernelEvalFunctional` / `composedFunctional`)
     on the same `L²(Ω)` Hilbert space, connecting Section 2 Examples 1 and 2 to Sections 3–6.
3. **Hilbert-space Remark 4.4 oblique-subspace counterexample (`lines 487–489`)**:
   - Proves `Papers.arxiv_2609_11960.not_generalizedSol_eq_moorePenrose_oblique_finTwo` on
     `EuclideanSpace ℝ (Fin 2)` with `φ 0 = ψ 0 = toDual ℝ _ (EuclideanSpace.single 0 1)` and
     oblique generator `h 0 = !₂[1, 1]`, showing that all hypotheses of the generalized-solution
     theorems hold (`hbiorth`, `hspan`) yet `Submodule.span ℝ (Set.range h) ≠ (ker Φ)ᗮ` and
     `generalizedSol ... = !₂[1, 1] ≠ !₂[1, 0] = (phiOp ...).moorePenrose ...`.

## Main declarations

* `Papers.arxiv_2609_11960.not_finiteDimensional_continuousMap_unitIcc`,
  `Papers.arxiv_2609_11960.unitIcc_continuousMap_not_parallelogram`,
  `Papers.arxiv_2609_11960.unitIcc_continuousMap_full_pipeline_witness`.
* `Papers.arxiv_2609_11960.not_finiteDimensional_lp_unitClosedBall`,
  `Papers.arxiv_2609_11960.subsetIntegralFunctional_two_linearIndependent_witness`,
  `Papers.arxiv_2609_11960.subsetIntegralFunctional_two_orthonormal_tikhonov_witness`,
  `Papers.arxiv_2609_11960.continuousKernelEvalFunctional_two_pipeline_witness`.
* `Papers.arxiv_2609_11960.not_generalizedSol_eq_moorePenrose_oblique_finTwo`.

## Source correspondence

* `FDR.tex`, Sections 1–6 (`lines 176–691`): end-to-end Banach
  and $L^2(\Omega)$ witnesses.
* `FDR.tex`, Section 4, final remark (`lines 487–489`):
  `Papers.arxiv_2609_11960.not_generalizedSol_eq_moorePenrose_oblique_finTwo`.

## Formalization Notes

* **Section 4, Hilbert-space Moore–Penrose remark (`FDR.tex`, lines 487–489)**:
  `Papers.arxiv_2609_11960.not_generalizedSol_eq_moorePenrose_oblique_finTwo` gives a minimal
  counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when `X₀ = span {h_1, …, h_k}` is
  oblique (`X₀ ≠ N(Φ)ᗮ`), `generalizedSol` (`!₂[1, 1]`) differs from `(phiOp ...).moorePenrose`
  (`!₂[1, 0]`), confirming the necessity of the subspace-alignment hypothesis `X₀ = N(Φ)ᗮ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2609_11960

section ContinuousMapBanachWitness

/-- The Banach space `C(↥(Set.Icc (0 : ℝ) 1), ℝ)` equipped with the supremum norm is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_continuousMap_unitIcc :
    ¬ FiniteDimensional ℝ C(↥(Set.Icc (0 : ℝ) 1), ℝ) := by
  intro hfin
  let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
  let N : ℕ := Module.finrank ℝ C(↥Ω, ℝ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let x : Fin N → ↥Ω := fun i ↦
    ⟨(i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN_real_pos.le,
      div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) hN_real_pos.le⟩
  have hx : Function.Injective x := by
    intro i j hij
    have heq : (i : ℝ) / N = (j : ℝ) / N := congrArg Subtype.val hij
    have hnat : (i : ℝ) = (j : ℝ) := (div_left_inj₀ hN_real_pos.ne').mp heq
    exact Fin.ext (Nat.cast_injective hnat)
  let ψ : Fin N → StrongDual ℝ C(↥Ω, ℝ) := fun i ↦ ContinuousMap.evalCLM ℝ (x i)
  let f : Fin N → C(↥Ω, ℝ) := lagrangeUrysohnTerm x hx
  have hbiorth : ∀ i j : Fin N, ψ i (f j) = if i = j then 1 else 0 := by
    intro i j
    simp only [ψ, f, ContinuousMap.evalCLM_apply]
    by_cases hij : i = j
    · subst hij
      simp [lagrangeUrysohnTerm_apply_self]
    · simp [hij, lagrangeUrysohnTerm_apply_ne x hx hij]
  have hli : LinearIndependent ℝ f := linearIndependent_of_biorthogonal hbiorth
  have hle : Fintype.card (Fin N) ≤ Module.finrank ℝ C(↥Ω, ℝ) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- The supremum norm on `C(↥(Set.Icc (0 : ℝ) 1), ℝ)` violates the parallelogram identity at
`h₀(t) = 1 - t` and `h₁(t) = t`, so `C(↥(Set.Icc (0 : ℝ) 1), ℝ)` is not a Hilbert space. -/
theorem unitIcc_continuousMap_not_parallelogram :
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let h₀ : C(↥Ω, ℝ) := ⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtype_val⟩
    let h₁ : C(↥Ω, ℝ) := ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩
    ‖h₀ + h₁‖ ^ 2 + ‖h₀ - h₁‖ ^ 2 ≠ 2 * (‖h₀‖ ^ 2 + ‖h₁‖ ^ 2) := by
  intro Ω h₀ h₁
  have h0_norm : ‖h₀‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro t
      rw [Real.norm_eq_abs, abs_le]
      have ht := t.2
      simp only [ContinuousMap.coe_mk, h₀]
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · simpa [h₀] using h₀.norm_coe_le_norm (0 : ↥Ω)
  have h1_norm : ‖h₁‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro t
      rw [Real.norm_eq_abs, abs_le]
      have ht := t.2
      simp only [ContinuousMap.coe_mk, h₁]
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · simpa [h₁] using h₁.norm_coe_le_norm (1 : ↥Ω)
  have hsum_norm : ‖h₀ + h₁‖ = 1 := by
    have heq : h₀ + h₁ = 1 := by
      ext t
      simp [h₀, h₁]
    rw [heq, norm_one]
  have hdiff_norm : ‖h₀ - h₁‖ = 1 := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro t
      rw [Real.norm_eq_abs, abs_le]
      have ht := t.2
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, h₀, h₁]
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    · simpa [h₀, h₁] using (h₀ - h₁).norm_coe_le_norm (0 : ↥Ω)
  rw [h0_norm, h1_norm, hsum_norm, hdiff_norm]
  norm_num

/-- Full infinite-dimensional non-Hilbert Banach-space witness on `C(↥(Set.Icc (0 : ℝ) 1), ℝ)`
with `n = 3`, `k = 2 < n`, `φ = ![evalCLM 0, evalCLM 1, evalCLM 0 + evalCLM 1]`, spanning subfamily
`ψ = ![φ 0, φ 1]`, biorthogonal basis `h = ![1 - t, t]`, weights `w = ![1, 2, 1]`, exact datum
`ξ = ![0, 0, 1]`, and noisy datum `ξtilde = ![0, 0, 1 + 1 / 8]`. -/
theorem unitIcc_continuousMap_full_pipeline_witness :
    let Ω : Set ℝ := Set.Icc (0 : ℝ) 1
    let φ : Fin 3 → StrongDual ℝ C(↥Ω, ℝ) :=
      ![ContinuousMap.evalCLM ℝ (0 : ↥Ω), ContinuousMap.evalCLM ℝ (1 : ↥Ω),
        ContinuousMap.evalCLM ℝ (0 : ↥Ω) + ContinuousMap.evalCLM ℝ (1 : ↥Ω)]
    let ψ : Fin 2 → StrongDual ℝ C(↥Ω, ℝ) := ![φ 0, φ 1]
    let h : Fin 2 → C(↥Ω, ℝ) :=
      ![⟨fun t ↦ 1 - (t : ℝ), continuous_const.sub continuous_subtype_val⟩,
        ⟨fun t ↦ (t : ℝ), continuous_subtype_val⟩]
    let w : Fin 3 → ℝ := ![1, 2, 1]
    let ξ : Fin 3 → ℝ := ![0, 0, 1]
    let ξtilde : Fin 3 → ℝ := ![0, 0, 1 + 1 / 8]
    ∃ (hw : ∀ i, 0 < w i)
      (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
      (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)),
      ¬ LinearIndependent ℝ φ ∧
      InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ ∉
        Set.range (phiOp φ (weightedInnerCore hw)) ∧
      LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        C(↥Ω, ℝ) →ₗ[ℝ] WeightedEuclideanSpace hw) ≠ ⊥ ∧
      LinearIndependent ℝ ψ ∧
      (gramMatrix φ h w = Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then 2 else 3) else 1) ∧
      (gramMatrix φ h w).PosDef ∧
      rhsVec φ h w ξ = ![1, 1] ∧
      exactCoeff φ h w ξ = ![2 / 5, 1 / 5] ∧
      sourceCoeff φ h w ξ = ![1 / 5, 0] ∧
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
        (2 / 5 : ℝ) • h 0 + (1 / 5 : ℝ) • h 1 ∧
      regCoeff φ h w ξ 1 = ![3 / 11, 2 / 11] ∧
      regSol φ h w ξ 1 = (3 / 11 : ℝ) • h 0 + (2 / 11 : ℝ) • h 1 ∧
      ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ = 1 / 8 ∧
      ‖WithLp.toLp 2 (exactCoeff φ h w ξ - regCoeff φ h w ξtilde ((1 / 8 : ℝ) ^ (2 / 3 : ℝ)))‖ ≤
        (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) * (1 / 8 : ℝ) ^ (2 / 3 : ℝ) ∧
      ‖generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) -
          regSol φ h w ξtilde ((1 / 8 : ℝ) ^ (2 / 3 : ℝ))‖ ≤
        (‖WithLp.toLp 2 (sourceCoeff φ h w ξ)‖ + 1 / 2) *
          Real.sqrt (∑ j : Fin 2, ‖h j‖ ^ 2) * (1 / 8 : ℝ) ^ (2 / 3 : ℝ) ∧
      normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξtilde 1) +
          (1 : ℝ) • ∑ j : Fin 2, ψ j (regSol φ h w ξtilde 1) • ψ j =
        phiAdjoint φ (weightedInnerCore hw)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξtilde) := by
  intro Ω φ ψ h w ξ ξtilde
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  have hbiorth : ∀ i j : Fin 2, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ψ, φ, h]
  have hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have h2 : φ 2 = ψ 0 + ψ 1 := rfl
        change φ 2 ∈ Submodule.span ℝ (Set.range ψ)
        rw [h2]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
  have hφ_not_li : ¬ LinearIndependent ℝ φ := by
    intro hli
    let c : Fin 3 → ℝ := ![1, 1, -1]
    have hsum : ∑ i : Fin 3, c i • φ i = 0 := by
      rw [Fin.sum_univ_three]
      ext f
      simp [c, φ]
      ring
    have hc := Fintype.linearIndependent_iff.mp hli c hsum 0
    simp [c] at hc
  have hξ_not_mem : InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ ∉
      Set.range (phiOp φ (weightedInnerCore hw)) := by
    rintro ⟨f, hf⟩
    have h0 : φ 0 f = 0 := by
      simpa [ofCore_phiOp_apply, ξ] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore 0) hf
    have h1 : φ 1 f = 0 := by
      simpa [ofCore_phiOp_apply, ξ] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore 1) hf
    have h2 : φ 2 f = 1 := by
      simpa [ofCore_phiOp_apply, ξ] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore 2) hf
    have h2_eq : φ 2 f = φ 0 f + φ 1 f := rfl
    linarith
  have hker_ne : LinearMap.ker (phiOp φ (weightedInnerCore hw) :
      C(↥Ω, ℝ) →ₗ[ℝ] WeightedEuclideanSpace hw) ≠ ⊥ := by
    intro hbot
    let fker : C(↥Ω, ℝ) :=
      ⟨fun t ↦ (t : ℝ) * (1 - (t : ℝ)),
        continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)⟩
    have hfker_mem : fker ∈ LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        C(↥Ω, ℝ) →ₗ[ℝ] WeightedEuclideanSpace hw) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext i
      fin_cases i <;> simp [ofCore_phiOp_apply, φ, fker]
    rw [hbot, Submodule.mem_bot] at hfker_mem
    let half : ↥Ω := ⟨1 / 2, by norm_num [Ω], by norm_num [Ω]⟩
    have hval := DFunLike.congr_fun hfker_mem half
    simp only [fker, ContinuousMap.coe_mk, ContinuousMap.zero_apply, half] at hval
    norm_num at hval
  have hψ_li : LinearIndependent ℝ ψ := linearIndependent_dual_of_biorthogonal hbiorth
  have hgram_eq : gramMatrix φ h w = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then 2 else 3) else 1 := by
    ext ℓ j
    fin_cases ℓ <;> fin_cases j <;>
      simp only [gramMatrix_apply, Fin.sum_univ_three, φ, h, w, Matrix.of_apply] <;>
      norm_num
  have hgram_posDef : (gramMatrix φ h w).PosDef :=
    gramMatrix_posDef φ h hw hbiorth hspan.le
  have hrhs_eq : rhsVec φ h w ξ = ![1, 1] := by
    ext ℓ
    fin_cases ℓ <;> simp only [rhsVec_apply, Fin.sum_univ_three, φ, h, w, ξ] <;> norm_num
  have hexact_eq : exactCoeff φ h w ξ = ![2 / 5, 1 / 5] := by
    symm
    refine (eq_exactCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hspan.le _ ξ).mpr ?_
    ext ℓ
    rw [hgram_eq, hrhs_eq]
    fin_cases ℓ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsource_eq : sourceCoeff φ h w ξ = ![1 / 5, 0] := by
    symm
    refine (eq_sourceCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth hspan.le _ ξ).mpr ?_
    ext ℓ
    rw [hgram_eq, hexact_eq]
    fin_cases ℓ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hgen_eq : generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
      (2 / 5 : ℝ) • h 0 + (1 / 5 : ℝ) • h 1 := by
    rw [← sum_exactCoeff_smul_eq_generalizedSol φ hw ψ h hbiorth hspan ξ, hexact_eq,
      Fin.sum_univ_two]
    rfl
  have hreg_eq : regCoeff φ h w ξ 1 = ![3 / 11, 2 / 11] := by
    symm
    refine (eq_regCoeff_iff_dampedGramMatrix_mulVec_eq φ h (fun i ↦ (hw i).le) ξ one_pos _).mpr ?_
    ext ℓ
    rw [dampedGramMatrix_mulVec, hgram_eq, hrhs_eq]
    fin_cases ℓ
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Fin.isValue, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  have hregSol_eq : regSol φ h w ξ 1 = (3 / 11 : ℝ) • h 0 + (2 / 11 : ℝ) • h 1 := by
    rw [regSol_def, hreg_eq, Fin.sum_univ_two]
    simp
  have hnoise_eq : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ = 1 / 8 := by
    have hsq : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ^ 2 =
        (1 / 8 : ℝ) ^ 2 := by
      rw [weightedNorm_sq_eq hw]
      simp only [InnerEuclideanSpace.ofCore_toCore, Pi.sub_apply, Fin.sum_univ_three, w, ξ, ξtilde]
      norm_num
    have hnonneg : 0 ≤ ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ :=
      norm_nonneg _
    nlinarith
  have hδ : (0 : ℝ) < 1 / 8 := by norm_num
  have hnoise_le : ‖InnerEuclideanSpace.toCore (weightedInnerCore hw) (ξ - ξtilde)‖ ≤ (1 / 8 : ℝ) :=
    hnoise_eq.le
  exact ⟨hw, hbiorth, hspan, hφ_not_li, hξ_not_mem, hker_ne, hψ_li, hgram_eq, hgram_posDef,
    hrhs_eq, hexact_eq, hsource_eq, hgen_eq, hreg_eq, hregSol_eq, hnoise_eq,
    norm_exactCoeff_sub_noisyRegCoeff_rpow φ h hw hbiorth hspan.le ξ ξtilde hδ hnoise_le,
    norm_generalizedSol_sub_noisyRegSol_rpow φ hw ψ h hbiorth hspan ξ ξtilde hδ hnoise_le,
    regSol_dual_tikhonov_eq φ hw ψ h hbiorth hspan ξtilde one_pos⟩

end ContinuousMapBanachWitness

section L2IntervalWitnesses

private lemma completeSpace_top_lp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
  have hcl : IsClosed ((⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :
      Set (Lp ℝ 2 (volume.restrict Ω))) := by
    rw [Submodule.top_coe]
    exact isClosed_univ
  hcl.completeSpace_coe

private lemma span_eq_orthogonal_ker_of_subset {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n k : ℕ} (φ : Fin n → StrongDual ℝ H) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ H) (h : Fin k → H)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (h_orth : ∀ j : Fin k, h j ∈ (LinearMap.ker (phiOp φ c : H →ₗ[ℝ] InnerEuclideanSpace c))ᗮ) :
    Submodule.span ℝ (Set.range h) =
      (LinearMap.ker (phiOp φ c : H →ₗ[ℝ] InnerEuclideanSpace c))ᗮ := by
  let K : Submodule ℝ H := LinearMap.ker (phiOp φ c : H →ₗ[ℝ] InnerEuclideanSpace c)
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr h_orth)) fun x hx ↦ ?_
  have hcomp := (isCompl_ker_phiOp_span φ c ψ h hbiorth hspan).codisjoint
  have hx_sup : x ∈ K ⊔ Submodule.span ℝ (Set.range h) := by
    rw [codisjoint_iff.mp hcomp]
    trivial
  obtain ⟨u, huK, v, hv_span, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hv_orth : v ∈ Kᗮ :=
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr h_orth)) hv_span
  have hu_orth : u ∈ Kᗮ := by
    simpa only [add_sub_cancel_right] using Kᗮ.sub_mem hx hv_orth
  have hu_inner : ⟪u, u⟫_ℝ = 0 := (Submodule.mem_orthogonal' K u).mp hu_orth u huK
  have hu0 : u = 0 := inner_self_eq_zero.mp hu_inner
  simpa only [hu0, zero_add] using hv_span

private lemma euclideanFinOne_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma euclideanFinOne_measEquiv_preimage_closedBall :
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    e ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
  intro e
  ext y
  have he_apply : e y = y 0 := rfl
  simp only [Set.mem_preimage, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, he_apply,
    euclideanFinOne_norm_eq_abs, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma euclideanFinOne_integral_quadratic_closedBall (a b c : ℝ) :
    ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
      (a + b * y 0 + c * (y 0) ^ 2) = a + c / 12 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have hpre : e ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
    euclideanFinOne_measEquiv_preimage_closedBall
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2)))
      (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    he.restrict_preimage measurableSet_Icc
  have hint :
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
          (a + b * y 0 + c * (y 0) ^ 2) =
        ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), (a + b * t + c * t ^ 2) := by
    rw [← hpre]
    exact hmp.integral_comp' (g := fun t : ℝ ↦ a + b * t + c * t ^ 2)
  rw [hint, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume (-1 / 2) (1 / 2) :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ b * t) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ c * t ^ 2) volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- On the compact unit interval `Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)`,
the Hilbert space `Lp ℝ 2 (volume.restrict Ω)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_unitClosedBall :
    ¬ FiniteDimensional ℝ
      (Lp ℝ 2 (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)))) := by
  intro hfin
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  let N : ℕ := Module.finrank ℝ (Lp ℝ 2 (volume.restrict Ω)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let S : Fin N → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦
    Ω ∩ {x | (k : ℝ) / (2 * N : ℝ) ≤ x 0 ∧ x 0 < ((k : ℝ) + 1) / (2 * N : ℝ)}
  have hS_meas : ∀ k : Fin N, MeasurableSet (S k) := fun k ↦ by
    refine Metric.isClosed_closedBall.measurableSet.inter ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
    exact (measurableSet_le measurable_const hcont.measurable).inter
      (measurableSet_lt hcont.measurable measurable_const)
  have hS_sub : ∀ k : Fin N, S k ⊆ Ω := fun _ ↦ Set.inter_subset_left
  have hΩ : IsCompact Ω := isCompact_closedBall 0 (1 / 2)
  have hS_ne_top : ∀ k : Fin N, (volume.restrict Ω) (S k) ≠ ∞ := fun k ↦ by
    rw [Measure.restrict_apply (hS_meas k), Set.inter_eq_left.mpr (hS_sub k)]
    exact ne_top_of_le_ne_top hΩ.measure_lt_top.ne (measure_mono (hS_sub k))
  have hS_pos : ∀ k : Fin N, 0 < (volume.restrict Ω).real (S k) := fun k ↦ by
    let c : EuclideanSpace ℝ (Fin 1) :=
      EuclideanSpace.single (0 : Fin 1) (((k : ℝ) + 1 / 2) / (2 * N : ℝ))
    let r : ℝ := 1 / (4 * N : ℝ)
    have hr : 0 < r := by positivity
    have hball_sub : Metric.ball c r ⊆ S k := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : |x 0 - ((k : ℝ) + 1 / 2) / (2 * N : ℝ)| < r := by
        have hc0 : c 0 = ((k : ℝ) + 1 / 2) / (2 * N : ℝ) := by simp [c]
        have hle : |x 0 - c 0| ≤ ‖x - c‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - c) (0 : Fin 1)
        rw [hc0] at hle
        exact hle.trans_lt hx
      rw [abs_lt] at hcoord
      have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      have h0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hlow : (k : ℝ) / (2 * N : ℝ) ≤ x 0 := by
        have h1 : (k : ℝ) / (2 * N : ℝ) = ((k : ℝ) + 1 / 2) / (2 * N : ℝ) - r := by
          dsimp [r]; field_simp [hN_real_pos.ne']; ring
        linarith [hcoord.1]
      have hhigh : x 0 < ((k : ℝ) + 1) / (2 * N : ℝ) := by
        have h1 : ((k : ℝ) + 1) / (2 * N : ℝ) = ((k : ℝ) + 1 / 2) / (2 * N : ℝ) + r := by
          dsimp [r]; field_simp [hN_real_pos.ne']; ring
        linarith [hcoord.2]
      have hx_nonneg : 0 ≤ x 0 := le_trans (div_nonneg h0 (by positivity)) hlow
      have hx_le : x 0 ≤ 1 / 2 := by
        have h2 : ((k : ℝ) + 1) / (2 * N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact hhigh.le.trans h2
      have hmem : x ∈ Ω := by
        rw [Metric.mem_closedBall, dist_zero_right, euclideanFinOne_norm_eq_abs,
          abs_of_nonneg hx_nonneg]
        exact hx_le
      exact ⟨hmem, hlow, hhigh⟩
    have hvol_pos : 0 < volume (Metric.ball c r) :=
      Metric.isOpen_ball.measure_pos volume ⟨c, Metric.mem_ball_self hr⟩
    have hμ_pos : 0 < (volume.restrict Ω) (S k) := by
      rw [Measure.restrict_apply (hS_meas k), Set.inter_eq_left.mpr (hS_sub k)]
      exact hvol_pos.trans_le (measure_mono hball_sub)
    exact ENNReal.toReal_pos hμ_pos.ne' (hS_ne_top k)
  have hS_disj : ∀ {j k : Fin N}, j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro x ⟨_, hj1, hj2⟩ ⟨_, hk1, hk2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
    · have hle : ((j : ℝ) + 1) / (2 * N : ℝ) ≤ (k : ℝ) / (2 * N : ℝ) := by
        have hlt_real : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        exact div_le_div_of_nonneg_right hlt_real (by positivity)
      linarith
    · have hle : ((k : ℝ) + 1) / (2 * N : ℝ) ≤ (j : ℝ) / (2 * N : ℝ) := by
        have hlt_real : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        exact div_le_div_of_nonneg_right hlt_real (by positivity)
      linarith
  let f : Fin N → Lp ℝ 2 (volume.restrict Ω) := fun k ↦
    indicatorConstLp 2 (hS_meas k) (hS_ne_top k) (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
    have hinner : ⟪f k, ∑ j : Fin N, c j • f j⟫_ℝ = 0 := by
      rw [hc, inner_zero_right]
    rw [inner_sum] at hinner
    simp only [inner_smul_right] at hinner
    have hdiag : ∀ j : Fin N, ⟪f k, f j⟫_ℝ =
        if j = k then (volume.restrict Ω).real (S k) else 0 := fun j ↦ by
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hS_meas k) (hS_meas j)
        (hS_ne_top k) (hS_ne_top j)]
      split_ifs with hjk
      · subst hjk; rw [Set.inter_self]
      · rw [(hS_disj (Ne.symm hjk)).inter_eq, measureReal_empty]
    simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right (hS_pos k).ne'
  have hle : Fintype.card (Fin N) ≤ Module.finrank ℝ (Lp ℝ 2 (volume.restrict Ω)) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma rankTwo_biorth_calc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) (k₀ k₁ : X)
    (h00 : φ 0 k₀ = 1) (h01 : φ 0 k₁ = 1) (h10 : φ 1 k₀ = 1) (h11 : φ 1 k₁ = 49 / 48) :
    let h : Fin 2 → X := ![(49 : ℝ) • k₀ - (48 : ℝ) • k₁, (-48 : ℝ) • k₀ + (48 : ℝ) • k₁]
    ∀ i j : Fin 2, φ i (h j) = if i = j then 1 else 0 := by
  intro h i j
  fin_cases i <;> fin_cases j
  · change φ 0 ((49 : ℝ) • k₀ - (48 : ℝ) • k₁) = 1
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h00, h01]
    norm_num
  · change φ 0 ((-48 : ℝ) • k₀ + (48 : ℝ) • k₁) = 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h00, h01]
    norm_num
  · change φ 1 ((49 : ℝ) • k₀ - (48 : ℝ) • k₁) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10, h11]
    norm_num
  · change φ 1 ((-48 : ℝ) • k₀ + (48 : ℝ) • k₁) = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h10, h11]
    norm_num

private lemma unitWeights_two_gramMatrix_eq_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) (h : Fin 2 → X) {w : Fin 2 → ℝ} (hw_eq : w = ![1, 1])
    (hbiorth : ∀ i j, φ i (h j) = if i = j then 1 else 0) :
    gramMatrix φ h w = 1 := by
  ext ℓ j
  fin_cases ℓ <;> fin_cases j <;> simp [gramMatrix_apply, hbiorth, hw_eq]

private lemma unitWeights_two_exactCoeff_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) (h : Fin 2 → X) {w : Fin 2 → ℝ} (hw_eq : w = ![1, 1])
    (hw : ∀ i, 0 < w i) (hbiorth : ∀ i j, φ i (h j) = if i = j then 1 else 0)
    (hgram : gramMatrix φ h w = 1) (ξ : Fin 2 → ℝ) :
    exactCoeff φ h w ξ = ξ := by
  symm
  refine (eq_exactCoeff_iff_gramMatrix_mulVec_eq φ h hw hbiorth le_rfl _ ξ).mpr ?_
  rw [hgram, Matrix.one_mulVec]
  ext ℓ
  fin_cases ℓ <;> simp [rhsVec_apply, hbiorth, hw_eq]

private lemma unitWeights_two_regCoeff_one_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) (h : Fin 2 → X) {w : Fin 2 → ℝ} (hw_eq : w = ![1, 1])
    (hw : ∀ i, 0 < w i) (hbiorth : ∀ i j, φ i (h j) = if i = j then 1 else 0)
    (hgram : gramMatrix φ h w = 1) (ξ : Fin 2 → ℝ) :
    regCoeff φ h w ξ 1 = (1 / 2 : ℝ) • ξ := by
  symm
  refine (eq_regCoeff_iff_dampedGramMatrix_mulVec_eq φ h (fun i ↦ (hw i).le) ξ one_pos _).mpr ?_
  rw [dampedGramMatrix_mulVec, hgram, Matrix.one_mulVec]
  ext ℓ
  have hrhs : rhsVec φ h w ξ ℓ = ξ ℓ := by
    fin_cases ℓ <;> simp [rhsVec_apply, hbiorth, hw_eq]
  rw [hrhs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

private lemma unitWeights_two_regSol_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) (h : Fin 2 → X) {w ξ : Fin 2 → ℝ} {a b : ℝ}
    (hreg : regCoeff φ h w ξ 1 = (1 / 2 : ℝ) • ξ)
    (ha : 1 / 2 * ξ 0 = a) (hb : 1 / 2 * ξ 1 = b) :
    regSol φ h w ξ 1 = a • h 0 + b • h 1 := by
  rw [regSol_def, hreg, Fin.sum_univ_two, ← ha, ← hb]
  rfl

private lemma unitWeights_two_genSol_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : Fin 2 → StrongDual ℝ X) {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i)
    (ψ : Fin 2 → StrongDual ℝ X) (h : Fin 2 → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {ξ : Fin 2 → ℝ} {a b : ℝ} (hexact : exactCoeff φ h w ξ = ξ)
    (ha : ξ 0 = a) (hb : ξ 1 = b) :
    generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
        (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
      a • h 0 + b • h 1 := by
  rw [← sum_exactCoeff_smul_eq_generalizedSol φ hw ψ h hbiorth hspan ξ, hexact, Fin.sum_univ_two,
    ← ha, ← hb]

private lemma unitInterval_halfSubsets_meas :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    ∀ i : Fin 2, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω := by
  intro Ω Ωs i
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  fin_cases i
  · exact ⟨Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le hcont.measurable measurable_const), Set.inter_subset_left⟩
  · exact ⟨Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_lt measurable_const hcont.measurable), Set.inter_subset_left⟩

private lemma unitInterval_halfSubsets_ne_top :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    ∀ i : Fin 2, (volume.restrict Ω) (Ωs i) ≠ ∞ := by
  intro Ω Ωs i
  have hΩ : IsCompact Ω := isCompact_closedBall 0 (1 / 2)
  have hΩs := unitInterval_halfSubsets_meas i
  rw [Measure.restrict_apply hΩs.1, Set.inter_eq_left.mpr hΩs.2]
  exact ne_top_of_le_ne_top hΩ.measure_lt_top.ne (measure_mono hΩs.2)

private lemma unitInterval_halfSubsets_vol :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    ∀ i : Fin 2, (volume.restrict Ω).real (Ωs i) = 1 / 2 := by
  intro Ω Ωs i
  have hΩs := unitInterval_halfSubsets_meas i
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have he_apply : ∀ y : EuclideanSpace ℝ (Fin 1), e y = y 0 := fun _ ↦ rfl
  rw [Measure.real_def, Measure.restrict_apply hΩs.1, Set.inter_eq_left.mpr hΩs.2]
  fin_cases i
  · have hpre : e ⁻¹' Set.Icc (-1 / 2 : ℝ) 0 = Ωs 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Icc, Ωs, Matrix.cons_val_zero, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Ω, Metric.mem_closedBall, dist_zero_right, he_apply,
        euclideanFinOne_norm_eq_abs, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨by linarith, h2⟩⟩
    change (volume (Ωs 0)).toReal = 1 / 2
    rw [← hpre, he.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    norm_num
  · have hpre : e ⁻¹' Set.Ioc (0 : ℝ) (1 / 2) = Ωs 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Ωs, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Ω, Metric.mem_closedBall, dist_zero_right, he_apply,
        euclideanFinOne_norm_eq_abs, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, by linarith⟩⟩
    change (volume (Ωs 1)).toReal = 1 / 2
    rw [← hpre, he.measure_preimage measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]
    norm_num

private lemma unitInterval_halfSubsets_disj :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    Disjoint (Ωs 0) (Ωs 1) := by
  intro Ω Ωs
  rw [Set.disjoint_left]
  rintro x ⟨_, hx0⟩ ⟨_, hx1⟩
  simp only [Set.mem_ofPred_eq] at hx0 hx1
  linarith

/-- Concrete $L^2(\Omega)$ subset-integral witness linking `subsetIntegralFunctional` to the full
normal-equation, biorthogonal interpolation, Moore–Penrose, and regularized pipeline on the
infinite-dimensional Hilbert space `Lp ℝ 2 (volume.restrict Ω)`
(`Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)`, half-intervals
`Ω₀ = Ω ∩ {x | x 0 ≤ 0}` and `Ω₁ = Ω ∩ {x | 0 < x 0}`). Establishes linear independence of `φ`,
surjectivity of `phiEvalMap φ`, explicit biorthogonal indicator functions, unique span interpolation
(`existsUnique_span_eval_eq`), Moore–Penrose agreement, and the dual Tikhonov equation
(`regSol_dual_tikhonov_eq`). -/
theorem subsetIntegralFunctional_two_linearIndependent_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    let w : Fin 2 → ℝ := ![1, 1]
    let ξ : Fin 2 → ℝ := ![1, -2]
    ∃ (hΩ : IsCompact Ω) (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω)
      (hμ : ∀ i, (volume.restrict Ω) (Ωs i) ≠ ∞)
      (hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))))
      (hw : ∀ i, 0 < w i),
      let φ := subsetIntegralFunctional hΩ 2 ⊤ Ωs hΩs
      let h : Fin 2 → ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) := fun i ↦
        (2 : ℝ) • ⟨indicatorConstLp 2 (hΩs i).1 (hμ i) (1 : ℝ), trivial⟩
      let ψ : Fin 2 → StrongDual ℝ ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) := φ
      ∃ (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
        (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)),
        have := hcomp
        ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict Ω)) ∧
        LinearIndependent ℝ φ ∧
        Function.Surjective (phiEvalMap φ) ∧
        (∀ ξ' : Fin 2 → ℝ,
          ∃! f₀ : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))),
            f₀ ∈ Submodule.span ℝ (Set.range h) ∧ phiEvalMap φ f₀ = ξ') ∧
        (gramMatrix φ h w).PosDef ∧
        gramMatrix φ h w = 1 ∧
        exactCoeff φ h w ξ = ξ ∧
        Submodule.span ℝ (Set.range h) =
          (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
            ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
              WeightedEuclideanSpace hw))ᗮ ∧
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
          (1 : ℝ) • h 0 + (-2 : ℝ) • h 1 ∧
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
          (phiOp φ (weightedInnerCore hw)).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) ∧
        regCoeff φ h w ξ 1 = ![1 / 2, -1] ∧
        regSol φ h w ξ 1 = (1 / 2 : ℝ) • h 0 + (-1 : ℝ) • h 1 ∧
        normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ 1) +
            (1 : ℝ) • ∑ j : Fin 2, ψ j (regSol φ h w ξ 1) • ψ j =
          phiAdjoint φ (weightedInnerCore hw)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  intro Ω Ωs w ξ
  have hΩ : IsCompact Ω := isCompact_closedBall 0 (1 / 2)
  have hΩs : ∀ i : Fin 2, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω := unitInterval_halfSubsets_meas
  have hμ : ∀ i : Fin 2, (volume.restrict Ω) (Ωs i) ≠ ∞ := unitInterval_halfSubsets_ne_top
  have hvol_half : ∀ i : Fin 2, (volume.restrict Ω).real (Ωs i) = 1 / 2 :=
    unitInterval_halfSubsets_vol
  have hdisj : Disjoint (Ωs 0) (Ωs 1) := unitInterval_halfSubsets_disj
  have hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
    @IsClosed.completeSpace_coe _ _ _ _ (by rw [Submodule.top_coe]; exact isClosed_univ)
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  refine ⟨hΩ, hΩs, hμ, hcomp, hw, ?_⟩
  intro φ h ψ
  let _ := hcomp
  let g : Fin 2 → Lp ℝ 2 (volume.restrict Ω) := fun i ↦
    indicatorConstLp 2 (hΩs i).1 (hμ i) (1 : ℝ)
  have hg_inner : ∀ i j : Fin 2, ⟪g i, g j⟫_ℝ = if i = j then 1 / 2 else 0 := fun i j ↦ by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hΩs i).1 (hΩs j).1 (hμ i) (hμ j)]
    fin_cases i <;> fin_cases j
    · simp [hvol_half 0]
    · simp [hdisj.inter_eq]
    · simp [hdisj.symm.inter_eq]
    · simp [hvol_half 1]
  have hφ_g : ∀ (i : Fin 2) (f : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))),
      φ i f = ⟪g i, (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := fun i f ↦ by
    rw [subsetIntegralFunctional_two_eq_inner hΩ Ωs hΩs i f, real_inner_comm]
  have hbiorth : ∀ i j : Fin 2, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    change φ i ((2 : ℝ) • ⟨g j, trivial⟩) = if i = j then 1 else 0
    rw [(φ i).map_smul, smul_eq_mul, hφ_g i ⟨g j, trivial⟩, hg_inner i j]
    split_ifs <;> norm_num
  have h_orth : ∀ j : Fin 2, h j ∈
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
          WeightedEuclideanSpace hw))ᗮ := by
    intro j
    rw [Submodule.mem_orthogonal']
    intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    have hfj : φ j f = 0 := by
      simpa [ofCore_phiOp_apply] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore j) hf
    rw [hφ_g] at hfj
    rw [Submodule.coe_inner]
    change ⟪(2 : ℝ) • g j, (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ = 0
    rw [real_inner_smul_left, hfj, mul_zero]
  have hφ_li : LinearIndependent ℝ φ := linearIndependent_dual_of_biorthogonal hbiorth
  have hφ_surj : Function.Surjective (phiEvalMap φ) :=
    surjective_phiEvalMap_iff_linearIndependent.mpr hφ_li
  have hgram_eq : gramMatrix φ h w = 1 :=
    unitWeights_two_gramMatrix_eq_one φ h rfl hbiorth
  have hgram_pos : (gramMatrix φ h w).PosDef :=
    gramMatrix_posDef φ h hw hbiorth le_rfl
  have hexact_eq : exactCoeff φ h w ξ = ξ :=
    unitWeights_two_exactCoeff_eq φ h rfl hw hbiorth hgram_eq ξ
  have horth : Submodule.span ℝ (Set.range h) =
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
          WeightedEuclideanSpace hw))ᗮ :=
    span_eq_orthogonal_ker_of_subset φ (weightedInnerCore hw) ψ h hbiorth rfl h_orth
  have hgen_vec : generalizedSol φ (weightedInnerCore hw) ψ h hbiorth rfl
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = (1 : ℝ) • h 0 + (-2 : ℝ) • h 1 :=
    unitWeights_two_genSol_eq φ hw ψ h hbiorth rfl hexact_eq rfl rfl
  have hreg_eq : regCoeff φ h w ξ 1 = (1 / 2 : ℝ) • ξ :=
    unitWeights_two_regCoeff_one_eq φ h rfl hw hbiorth hgram_eq ξ
  have hreg_vec : regCoeff φ h w ξ 1 = ![1 / 2, -1] := by
    rw [hreg_eq]
    ext i
    fin_cases i <;> simp [ξ]
  have hregSol_vec : regSol φ h w ξ 1 = (1 / 2 : ℝ) • h 0 + (-1 : ℝ) • h 1 :=
    unitWeights_two_regSol_eq φ h hreg_eq (by simp [ξ]) (by simp [ξ])
  refine ⟨hbiorth, rfl, not_finiteDimensional_lp_unitClosedBall,
    hφ_li, hφ_surj, fun ξ' ↦ existsUnique_span_eval_eq hbiorth ξ',
    hgram_pos, hgram_eq, hexact_eq, horth, hgen_vec,
    generalizedSol_eq_moorePenrose φ (weightedInnerCore hw) ψ h hbiorth rfl horth _,
    hreg_vec, hregSol_vec,
    regSol_dual_tikhonov_eq φ hw ψ h hbiorth rfl ξ one_pos⟩

/-- Orthonormal Riesz specialization of
`Papers.arxiv_2609_11960.subsetIntegralFunctional_two_linearIndependent_witness`: scaling the two
half-interval indicator functionals by `√2` yields an orthonormal Riesz pair `(ψ_on, h_on)`
satisfying `ψ_on j = InnerProductSpace.toDual ℝ _ (h_on j)` and identifying
`regSol φ h_on w ξ 1` with `(phiOp φ (weightedInnerCore hw)).tikhonovOp one_pos ...`. -/
theorem subsetIntegralFunctional_two_orthonormal_tikhonov_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let Ωs : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
      ![Ω ∩ {x | x 0 ≤ 0}, Ω ∩ {x | 0 < x 0}]
    let w : Fin 2 → ℝ := ![1, 1]
    let ξ : Fin 2 → ℝ := ![1, -2]
    ∃ (hΩ : IsCompact Ω) (hΩs : ∀ i, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω)
      (hμ : ∀ i, (volume.restrict Ω) (Ωs i) ≠ ∞)
      (hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))))
      (hw : ∀ i, 0 < w i),
      let φ := subsetIntegralFunctional hΩ 2 ⊤ Ωs hΩs
      let ψ_on : Fin 2 → StrongDual ℝ ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
        fun i ↦ (Real.sqrt 2 : ℝ) • φ i
      let h_on : Fin 2 → ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) := fun i ↦
        (Real.sqrt 2 : ℝ) • ⟨indicatorConstLp 2 (hΩs i).1 (hμ i) (1 : ℝ), trivial⟩
      have := hcomp
      (∀ i j, ψ_on i (h_on j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range ψ_on) = Submodule.span ℝ (Set.range φ) ∧
      (∀ j, ψ_on j = InnerProductSpace.toDual ℝ
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (h_on j)) ∧
      regSol φ h_on w ξ 1 =
        (phiOp φ (weightedInnerCore hw)).tikhonovOp one_pos
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  intro Ω Ωs w ξ
  have hΩ : IsCompact Ω := isCompact_closedBall 0 (1 / 2)
  have hΩs : ∀ i : Fin 2, MeasurableSet (Ωs i) ∧ Ωs i ⊆ Ω := unitInterval_halfSubsets_meas
  have hμ : ∀ i : Fin 2, (volume.restrict Ω) (Ωs i) ≠ ∞ := unitInterval_halfSubsets_ne_top
  have hvol_half : ∀ i : Fin 2, (volume.restrict Ω).real (Ωs i) = 1 / 2 :=
    unitInterval_halfSubsets_vol
  have hdisj : Disjoint (Ωs 0) (Ωs 1) := unitInterval_halfSubsets_disj
  have hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
    @IsClosed.completeSpace_coe _ _ _ _ (by rw [Submodule.top_coe]; exact isClosed_univ)
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  refine ⟨hΩ, hΩs, hμ, hcomp, hw, ?_⟩
  intro φ ψ_on h_on
  let _ := hcomp
  let g : Fin 2 → Lp ℝ 2 (volume.restrict Ω) := fun i ↦
    indicatorConstLp 2 (hΩs i).1 (hμ i) (1 : ℝ)
  have hg_inner : ∀ i j : Fin 2, ⟪g i, g j⟫_ℝ = if i = j then 1 / 2 else 0 := fun i j ↦ by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hΩs i).1 (hΩs j).1 (hμ i) (hμ j)]
    fin_cases i <;> fin_cases j
    · simp [hvol_half 0]
    · simp [hdisj.inter_eq]
    · simp [hdisj.symm.inter_eq]
    · simp [hvol_half 1]
  have hφ_g : ∀ (i : Fin 2) (f : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))),
      φ i f = ⟪g i, (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ := fun i f ↦ by
    rw [subsetIntegralFunctional_two_eq_inner hΩ Ωs hΩs i f, real_inner_comm]
  have hbiorth_on : ∀ i j : Fin 2, ψ_on i (h_on j) = if i = j then 1 else 0 := fun i j ↦ by
    change ((Real.sqrt 2 : ℝ) • φ i) ((Real.sqrt 2 : ℝ) • ⟨g j, trivial⟩) =
      if i = j then 1 else 0
    rw [smul_apply, (φ i).map_smul, smul_eq_mul, smul_eq_mul, hφ_g i ⟨g j, trivial⟩, hg_inner i j]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    split_ifs <;> nlinarith [hsq]
  have hspan_on : Submodule.span ℝ (Set.range ψ_on) = Submodule.span ℝ (Set.range φ) := by
    have hsqrt_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      exact Submodule.smul_mem _ (Real.sqrt 2) (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      have hi : φ i = (Real.sqrt 2)⁻¹ • ψ_on i := by
        simp [ψ_on, inv_smul_smul₀ hsqrt_ne]
      rw [hi]
      exact Submodule.smul_mem _ (Real.sqrt 2)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
  have h_riesz : ∀ j : Fin 2, ψ_on j = InnerProductSpace.toDual ℝ
      ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (h_on j) := by
    intro j
    ext f
    rw [InnerProductSpace.toDual_apply_apply]
    change (Real.sqrt 2 : ℝ) * φ j f =
      ⟪(Real.sqrt 2 : ℝ) • g j, (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ
    rw [real_inner_smul_left, hφ_g]
  refine ⟨hbiorth_on, hspan_on, h_riesz,
    regSol_eq_tikhonovOp_of_riesz φ hw ψ_on h_on hbiorth_on hspan_on h_riesz ξ one_pos⟩

/-- Concrete $L^2(\Omega)$ continuous-kernel witness linking `continuousKernelEvalFunctional` and
`composedFunctional` to the full normal-equation, Gram, Moore–Penrose, and regularized pipeline
on `Ω = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)` using the rank-two kernel
`k(u, v) = 1 + u 0 * v 0` at nodes `x₀ = 0`, `x₁ = 1 / 2`. -/
theorem continuousKernelEvalFunctional_two_pipeline_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
    let w : Fin 2 → ℝ := ![1, 1]
    let ξ : Fin 2 → ℝ := ![1, 0]
    ∃ (hΩ : IsCompact Ω) (x : Fin 2 → ↥Ω)
      (hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))))
      (hw : ∀ i, 0 < w i),
      let k : C(↥Ω × ↥Ω, ℝ) :=
        ⟨fun p ↦ 1 + (p.1 : EuclideanSpace ℝ (Fin 1)) 0 * (p.2 : EuclideanSpace ℝ (Fin 1)) 0,
          continuous_const.add
            (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp
                (continuous_subtype_val.comp continuous_snd)))⟩
      let φ := continuousKernelEvalFunctional hΩ 2 ⊤ k x
      let k₀ : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
        ⟨continuousKernelSliceL2 hΩ k (x 0), trivial⟩
      let k₁ : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
        ⟨continuousKernelSliceL2 hΩ k (x 1), trivial⟩
      let h : Fin 2 → ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
        ![(49 : ℝ) • k₀ - (48 : ℝ) • k₁, (-48 : ℝ) • k₀ + (48 : ℝ) • k₁]
      let ψ : Fin 2 → StrongDual ℝ ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) := φ
      ∃ (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
        (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)),
        have := hcomp
        φ = composedFunctional (continuousKernelIntegralCLM hΩ 2 ⊤ k)
          (fun i ↦ ContinuousMap.evalCLM ℝ (x i)) ∧
        ⟪continuousKernelSliceL2 hΩ k (x 0), continuousKernelSliceL2 hΩ k (x 0)⟫_ℝ = 1 ∧
        ⟪continuousKernelSliceL2 hΩ k (x 0), continuousKernelSliceL2 hΩ k (x 1)⟫_ℝ = 1 ∧
        ⟪continuousKernelSliceL2 hΩ k (x 1), continuousKernelSliceL2 hΩ k (x 1)⟫_ℝ = 49 / 48 ∧
        LinearIndependent ℝ φ ∧
        Function.Surjective (phiEvalMap φ) ∧
        (∀ ξ' : Fin 2 → ℝ,
          ∃! f₀ : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))),
            f₀ ∈ Submodule.span ℝ (Set.range h) ∧ phiEvalMap φ f₀ = ξ') ∧
        (gramMatrix φ h w).PosDef ∧
        gramMatrix φ h w = 1 ∧
        Submodule.span ℝ (Set.range h) =
          (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
            ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
              WeightedEuclideanSpace hw))ᗮ ∧
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = h 0 ∧
        generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) =
          (phiOp φ (weightedInnerCore hw)).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) ∧
        normalDualOp φ (weightedInnerCore hw) (regSol φ h w ξ 1) +
            (1 : ℝ) • ∑ j : Fin 2, ψ j (regSol φ h w ξ 1) • ψ j =
          phiAdjoint φ (weightedInnerCore hw)
            (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  intro Ω w ξ
  have hΩ : IsCompact Ω := isCompact_closedBall 0 (1 / 2)
  have hcomp : CompleteSpace ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :=
    @IsClosed.completeSpace_coe _ _ _ _ (by rw [Submodule.top_coe]; exact isClosed_univ)
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by
    fin_cases i <;> norm_num [w]
  let p0 : EuclideanSpace ℝ (Fin 1) := 0
  let p1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2)
  have hp0 : p0 ∈ Ω := by simp [Ω, p0]
  have hp1 : p1 ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right, euclideanFinOne_norm_eq_abs]
    simp [p1]
  let x : Fin 2 → ↥Ω := ![⟨p0, hp0⟩, ⟨p1, hp1⟩]
  refine ⟨hΩ, x, hcomp, hw, ?_⟩
  intro k φ k₀ k₁ h ψ
  let _ := hcomp
  have hx0 : (x 0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
    simp [x, p0]
  have hx1 : (x 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 / 2 := by
    simp [x, p1]
  have hk_inner_eq : ∀ (i j : Fin 2) (a b c : ℝ),
      (∀ (y : EuclideanSpace ℝ (Fin 1)) (hy : y ∈ Ω),
        k (x j, ⟨y, hy⟩) * k (x i, ⟨y, hy⟩) = a + b * y 0 + c * (y 0) ^ 2) →
      ⟪continuousKernelSliceL2 hΩ k (x i), continuousKernelSliceL2 hΩ k (x j)⟫_ℝ =
        a + c / 12 := by
    intro i j a b c hquad
    rw [L2.inner_def]
    have hae :
        (fun y ↦ ⟪(continuousKernelSliceL2 hΩ k (x i) : EuclideanSpace ℝ (Fin 1) → ℝ) y,
            (continuousKernelSliceL2 hΩ k (x j) : EuclideanSpace ℝ (Fin 1) → ℝ) y⟫_ℝ) =ᵐ[
          volume.restrict Ω]
          fun y ↦ a + b * y 0 + c * (y 0) ^ 2 := by
      filter_upwards [continuousKernelSliceL2_ae_eq hΩ k (x i),
        continuousKernelSliceL2_ae_eq hΩ k (x j),
        ae_restrict_mem hΩ.isClosed.measurableSet] with y hyi hyj hyΩ
      rw [RCLike.inner_apply, RCLike.conj_to_real, hyi, hyj,
        continuousKernelExt_of_mem k (x j) hyΩ, continuousKernelExt_of_mem k (x i) hyΩ]
      exact hquad y hyΩ
    rw [integral_congr_ae hae]
    exact euclideanFinOne_integral_quadratic_closedBall a b c
  have hk00 : ⟪continuousKernelSliceL2 hΩ k (x 0), continuousKernelSliceL2 hΩ k (x 0)⟫_ℝ = 1 := by
    simpa using hk_inner_eq 0 0 1 0 0 fun y hy ↦ by
      simp [k, hx0]
  have hk01 : ⟪continuousKernelSliceL2 hΩ k (x 0), continuousKernelSliceL2 hΩ k (x 1)⟫_ℝ = 1 := by
    simpa using hk_inner_eq 0 1 1 (1 / 2) 0 fun y hy ↦ by
      simp [k, hx0, hx1]
  have hk10 : ⟪continuousKernelSliceL2 hΩ k (x 1), continuousKernelSliceL2 hΩ k (x 0)⟫_ℝ = 1 := by
    rw [real_inner_comm]
    exact hk01
  have hk11 :
      ⟪continuousKernelSliceL2 hΩ k (x 1), continuousKernelSliceL2 hΩ k (x 1)⟫_ℝ = 49 / 48 := by
    have hcalc := hk_inner_eq 1 1 1 1 (1 / 4) fun y hy ↦ by
      simp [k, hx1]
      ring
    linarith [hcalc]
  have hφ_k : ∀ (i : Fin 2) (f : ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))),
      φ i f = ⟪continuousKernelSliceL2 hΩ k (x i), (f : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ :=
    fun i f ↦ by
      rw [continuousKernelEvalFunctional_two_eq_inner hΩ k x i f, real_inner_comm]
  have hφ00 : φ 0 k₀ = 1 := by rw [hφ_k 0 k₀]; exact hk00
  have hφ01 : φ 0 k₁ = 1 := by rw [hφ_k 0 k₁]; exact hk01
  have hφ10 : φ 1 k₀ = 1 := by rw [hφ_k 1 k₀]; exact hk10
  have hφ11 : φ 1 k₁ = 49 / 48 := by rw [hφ_k 1 k₁]; exact hk11
  have hbiorth : ∀ i j : Fin 2, ψ i (h j) = if i = j then 1 else 0 :=
    rankTwo_biorth_calc φ k₀ k₁ hφ00 hφ01 hφ10 hφ11
  have hk_orth : ∀ i : Fin 2, (⟨continuousKernelSliceL2 hΩ k (x i), trivial⟩ :
      ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)))) ∈
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
          WeightedEuclideanSpace hw))ᗮ := by
    intro i
    rw [Submodule.mem_orthogonal']
    intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    have hfi : φ i f = 0 := by
      simpa [ofCore_phiOp_apply] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore i) hf
    rw [hφ_k] at hfi
    rw [Submodule.coe_inner]
    exact hfi
  have h_orth : ∀ j : Fin 2, h j ∈
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
          WeightedEuclideanSpace hw))ᗮ := by
    intro j
    fin_cases j
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hk_orth 0))
        (Submodule.smul_mem _ _ (hk_orth 1))
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hk_orth 0))
        (Submodule.smul_mem _ _ (hk_orth 1))
  have hφ_li : LinearIndependent ℝ φ := linearIndependent_dual_of_biorthogonal hbiorth
  have hφ_surj : Function.Surjective (phiEvalMap φ) :=
    surjective_phiEvalMap_iff_linearIndependent.mpr hφ_li
  have hgram_eq : gramMatrix φ h w = 1 :=
    unitWeights_two_gramMatrix_eq_one φ h rfl hbiorth
  have hgram_pos : (gramMatrix φ h w).PosDef :=
    gramMatrix_posDef φ h hw hbiorth le_rfl
  have hexact_eq : exactCoeff φ h w ξ = ξ :=
    unitWeights_two_exactCoeff_eq φ h rfl hw hbiorth hgram_eq ξ
  have horth : Submodule.span ℝ (Set.range h) =
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        ↥(⊤ : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω))) →ₗ[ℝ]
          WeightedEuclideanSpace hw))ᗮ :=
    span_eq_orthogonal_ker_of_subset φ (weightedInnerCore hw) ψ h hbiorth rfl h_orth
  have hgen0 : generalizedSol φ (weightedInnerCore hw) ψ h hbiorth rfl
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = h 0 := by
    refine (unitWeights_two_genSol_eq φ hw ψ h hbiorth rfl hexact_eq rfl rfl).trans ?_
    simp [ξ]
  refine ⟨hbiorth, rfl, continuousKernelEvalFunctional_eq_composedFunctional hΩ 2 ⊤ k x,
    hk00, hk01, hk11, hφ_li, hφ_surj, fun ξ' ↦ existsUnique_span_eval_eq hbiorth ξ',
    hgram_pos, hgram_eq, horth, hgen0,
    generalizedSol_eq_moorePenrose φ (weightedInnerCore hw) ψ h hbiorth rfl horth _,
    regSol_dual_tikhonov_eq φ hw ψ h hbiorth rfl ξ one_pos⟩

end L2IntervalWitnesses

section HilbertObliqueCounterexample

/-- Counterexample showing that in a Hilbert space `EuclideanSpace ℝ (Fin 2)`, an oblique
biorthogonal choice can violate Moore–Penrose agreement: taking
`φ 0 = ψ 0 = toDual ℝ _ (EuclideanSpace.single 0 1)` and `h 0 = !₂[1, 1]` satisfies `hbiorth` and
`hspan`, yet `Submodule.span ℝ (Set.range h) ≠ (LinearMap.ker (phiOp ...))ᗮ`, so for `w = ![1]`
and `ξ = ![1]`, `generalizedSol` yields `!₂[1, 1]` while `moorePenrose` yields `!₂[1, 0]`. -/
theorem not_generalizedSol_eq_moorePenrose_oblique_finTwo :
    let φ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ![InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1)]
    let ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := φ
    let h : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1]]
    let w : Fin 1 → ℝ := ![1]
    let ξ : Fin 1 → ℝ := ![1]
    ∃ (hw : ∀ i, 0 < w i)
      (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
      (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)),
      Submodule.span ℝ (Set.range h) ≠
        (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WeightedEuclideanSpace hw))ᗮ ∧
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = !₂[1, 1] ∧
      (phiOp φ (weightedInnerCore hw)).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = !₂[1, 0] ∧
      generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) ≠
        (phiOp φ (weightedInnerCore hw)).moorePenrose (Submodule.isClosed_of_finiteDimensional _)
          (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) := by
  intro φ ψ h w ξ
  have hw : ∀ i : Fin 1, 0 < w i := fun i ↦ by
    fin_cases i
    norm_num [w]
  have hφ0 : ∀ x : EuclideanSpace ℝ (Fin 2), φ 0 x = x 0 := fun x ↦ by
    simp [φ, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hbiorth : ∀ i j : Fin 1, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi
    subst hj
    simp [ψ, hφ0, h]
  have hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := rfl
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have he₀_ker_orth : e₀ ∈ (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WeightedEuclideanSpace hw))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    have hz0 : z 0 = 0 := by
      simpa [ofCore_phiOp_apply, hφ0] using
        congrArg (fun u : WeightedEuclideanSpace hw ↦ u.ofCore 0) hz
    simp only [e₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change z 0 * 1 + z 1 * 0 = 0
    rw [hz0]
    ring
  have hφ_e₀ : phiOp φ (weightedInnerCore hw) e₀ =
      InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [ofCore_phiOp_apply, hφ0, e₀, ξ]
  have hmp : (phiOp φ (weightedInnerCore hw)).moorePenrose
      (Submodule.isClosed_of_finiteDimensional _)
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = !₂[1, 0] := by
    have hcomp := DFunLike.congr_fun
      ((phiOp φ (weightedInnerCore hw)).moorePenrose_comp_eq_starProjection_ker_orthogonal
        (Submodule.isClosed_of_finiteDimensional _)) e₀
    change (phiOp φ (weightedInnerCore hw)).moorePenrose
        (Submodule.isClosed_of_finiteDimensional _)
        (phiOp φ (weightedInnerCore hw) e₀) = _ at hcomp
    rw [hφ_e₀, Submodule.starProjection_eq_self_iff.mpr he₀_ker_orth] at hcomp
    exact hcomp
  have hgen : generalizedSol φ (weightedInnerCore hw) ψ h hbiorth hspan
      (InnerEuclideanSpace.toCore (weightedInnerCore hw) ξ) = !₂[1, 1] := by
    symm
    refine eq_generalizedSol_of_mem_span_of_normal_eq φ (weightedInnerCore hw) ψ h hbiorth hspan
      (Submodule.subset_span ⟨0, rfl⟩) ?_
    rw [normalDualOp_apply]
    congr 1
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [ofCore_phiOp_apply, hφ0, ξ]
  have hne_vec : (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp at h1
  have hne_sub : Submodule.span ℝ (Set.range h) ≠
      (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WeightedEuclideanSpace hw))ᗮ := by
    intro heq
    have hmem : h 0 ∈ (LinearMap.ker (phiOp φ (weightedInnerCore hw) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WeightedEuclideanSpace hw))ᗮ := by
      rw [← heq]
      exact Submodule.subset_span ⟨0, rfl⟩
    have he₁_ker : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
        LinearMap.ker (phiOp φ (weightedInnerCore hw) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] WeightedEuclideanSpace hw) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [ofCore_phiOp_apply, hφ0]
    have hinner : ⟪h 0, !₂[(0 : ℝ), 1]⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ (h 0)).mp hmem _ he₁_ker
    simp only [h, Matrix.cons_val_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at hinner
    change (0 : ℝ) * 1 + 1 * 1 = 0 at hinner
    norm_num at hinner
  exact ⟨hw, hbiorth, hspan, hne_sub, hgen, hmp, by rw [hgen, hmp]; exact hne_vec⟩

end HilbertObliqueCounterexample

end Papers.arxiv_2609_11960
