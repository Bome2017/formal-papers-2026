module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13243.CoordinatePartitionProposals
public import Papers.arxiv_2607_13243.GeometricKernel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Errata Counterexamples: Identifiability, Geometric MCMC, Level-Set Geometry, and HIV Combination

Formalizes seven compiling counterexamples refuting literal errata in `arXiv:2607.13243v1`:
1. `erratum_def_noniden`: vector-vs-coordinate typo in `\label{def:noniden}`.
2. `erratum_lem_mhgeo_swapped_not_reversible` and `erratum_alg_IAGMCMC_order`: swapped inverse
   arguments in `\eqref{eq:mhgeo}` and reversed kernel composition order
   in `\label{alg:IAGMCMC}`.
3. `erratum_lem_3_2_global_fiber`: global-in-dependent-space (`U × ℝ^q`) graph failure for
   `\label{lem:3.2}`.
4. `erratum_ex2_indepGram_singular`: singular independent-block Gram matrix `G(θ')` in Example 2.
5. `erratum_sec3_2_3_omitted_jacobian`: omission of the coarea Jacobian `J_ξ(θ)` in Section 3.2.3.
6. `erratum_sec4_2_hiv_combination_typo`: `\lambda c / N` typo vs `\lambda N / c` in Section 4.2.

## Main declarations
- `Papers.arxiv_2607_13243.erratum_def_noniden`
- `Papers.arxiv_2607_13243.erratum_lem_mhgeo_swapped_not_reversible`
- `Papers.arxiv_2607_13243.erratum_alg_IAGMCMC_order`
- `Papers.arxiv_2607_13243.erratum_lem_3_2_global_fiber`
- `Papers.arxiv_2607_13243.erratum_ex2_indepGram_singular`
- `Papers.arxiv_2607_13243.erratum_sec3_2_3_omitted_jacobian`
- `Papers.arxiv_2607_13243.erratum_sec4_2_hiv_combination_typo`

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  `\label{def:noniden}` (L148–157), `\label{lem:mhgeo}` / `\eqref{eq:mhgeo}` (L450–476),
  `\label{lem:3.2}` (L1101–1177), Example 2 (L2086–2095),
  Section 3.2.3 (L2471–2520), and Section 4.2 (L3310–3498).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Function ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2607_13243

/-! ### 1. Definition `\label{def:noniden}` Vector-vs-Coordinate Typo -/

/-- Counterexample for `\label{def:noniden}`: a coordinate `\theta_0 = \beta` can be structurally
globally identifiable (`IsStructurallyGloballyIdentifiableCoord`) while the full parameter vector
`\boldsymbol{\theta} = (\beta, x_0)` is not (`¬ IsStructurallyGloballyIdentifiable`). -/
theorem erratum_def_noniden :
    let M : ParametricODEModel 1 1 1 :=
      ⟨fun _ _ ↦ 0, fun _ β ↦ β, Set.univ⟩
    IsStructurallyGloballyIdentifiableCoord M Set.univ 0 ∧
      ¬ IsStructurallyGloballyIdentifiable M Set.univ := by
  dsimp only
  let M : ParametricODEModel 1 1 1 := ⟨fun _ _ ↦ 0, fun _ β ↦ β, Set.univ⟩
  refine ⟨?_, ?_⟩
  · rw [isStructurallyGloballyIdentifiableCoord_iff]
    refine ae_of_all _ fun θStar θ _ heq ↦ ?_
    let x₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (splitParam θ).2
    let x₂ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (splitParam θStar).2
    have hx₁ : M.IsTrajectory θ Set.univ x₁ :=
      ⟨mem_univ 0, rfl, fun t _ ↦ hasDerivWithinAt_const t Set.univ _⟩
    have hx₂ : M.IsTrajectory θStar Set.univ x₂ :=
      ⟨mem_univ 0, rfl, fun t _ ↦ hasDerivWithinAt_const t Set.univ _⟩
    have hout : M.outputAt θ x₁ 0 = M.outputAt θStar x₂ 0 := heq x₁ x₂ hx₁ hx₂ 0 (mem_univ 0)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hout
    simpa [M, ParametricODEModel.outputAt_apply, splitParam_fst_apply] using h0
  · intro hfull
    rw [isStructurallyGloballyIdentifiable_iff, Measure.restrict_univ] at hfull
    obtain ⟨θStar, hStar⟩ := hfull.exists
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θStar 0, θStar 1 + 1]
    have heq : M.IsObsEquivalentOn Set.univ θ θStar := by
      intro x₁ x₂ _ _ t _
      ext j; fin_cases j
      simp [M, ParametricODEModel.outputAt_apply, splitParam_fst_apply, θ]
    have hθ_eq : θ = θStar := hStar θ (mem_univ θ) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hθ_eq
    simp [θ] at h1

/-! ### 2. Swapped Inverse Arguments in `\eqref{eq:mhgeo}` and Order in `\label{alg:IAGMCMC}` -/

/-- Counterexample for `\eqref{eq:mhgeo}`: the literal acceptance formula
with `q_P(T_M^{-1}(\theta') \mid \theta') / q_P(T_M^{-1}(\theta) \mid \theta)` fails detailed
balance (`¬ κSwapped.IsReversible`) on `ℝ` with `T_M x = x + 1` and `T_M^{-1} x = x - 1`. -/
theorem erratum_lem_mhgeo_swapped_not_reversible :
    let π : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp (-|x|)
    let q_P : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2) * Real.exp (-|y - (x + 1)|)
    let T_inv : ℝ → ℝ := fun x ↦ x - 1
    let P : Kernel ℝ ℝ :=
      proposalDensityKernel volume (fun θ θ' ↦ ENNReal.ofReal (q_P θ (T_inv θ')))
    let αSwapped : ℝ → ℝ → ℝ≥0∞ := fun θ θ' ↦
      if ENNReal.ofReal (π θ * q_P θ (T_inv θ)) = 0 then 1
      else min 1 (ENNReal.ofReal (π θ' * q_P θ' (T_inv θ')) /
        ENNReal.ofReal (π θ * q_P θ (T_inv θ)))
    let κSwapped : Kernel ℝ ℝ := acceptRejectKernel P αSwapped
    ¬ κSwapped.IsReversible (volume.withDensity fun x ↦ ENNReal.ofReal (π x)) := by
  intro π q_P T_inv P αSwapped κSwapped hrev
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (π x)
  let A : Set ℝ := Icc (0 : ℝ) 1
  let B : Set ℝ := Icc (2 : ℝ) 3
  have hπ_meas : Measurable π := by fun_prop
  have hπ_pos : ∀ x : ℝ, 0 < π x := fun x ↦ by dsimp [π]; positivity
  have hq_self : ∀ x : ℝ, q_P x (T_inv x) = (1 / 2) * Real.exp (-2) := fun x ↦ by
    have hsub : T_inv x - (x + 1) = (-2 : ℝ) := by dsimp [T_inv]; ring
    dsimp [q_P]; rw [hsub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq_meas :
      Measurable (Function.uncurry fun θ θ' : ℝ ↦ ENNReal.ofReal (q_P θ (T_inv θ'))) := by
    dsimp [q_P, T_inv]; fun_prop
  have : IsSFiniteKernel P :=
    isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
  have hα_meas : Measurable (Function.uncurry αSwapped) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (π p.1 * q_P p.1 (T_inv p.1))) := by
      dsimp [π, q_P, T_inv]; fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (π p.2 * q_P p.2 (T_inv p.2))) := by
      dsimp [π, q_P, T_inv]; fun_prop
    exact Measurable.ite (h1 (measurableSet_singleton 0)) measurable_const
      (measurable_const.min (h2.div h1))
  have heq := hrev (A := A) (B := B) measurableSet_Icc measurableSet_Icc
  have hLHS_eq : ∫⁻ θ in A, κSwapped θ B ∂μ =
      ∫⁻ θ in A, ENNReal.ofReal (π θ) *
        ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ∂volume := by
    have hinner : ∀ θ ∈ A, κSwapped θ B =
        ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume := fun θ hθ ↦ by
      have hnot : θ ∉ B := fun hB ↦ by linarith [hθ.2, hB.1]
      rw [acceptRejectKernel_apply' P hα_meas θ measurableSet_Icc,
        Set.indicator_of_notMem hnot, zero_mul, add_zero]
      dsimp only [P]
      rw [proposalDensityKernel_apply volume hq_meas θ,
        setLIntegral_withDensity_eq_setLIntegral_mul volume hq_meas.of_uncurry_left
          hα_meas.of_uncurry_left measurableSet_Icc]
      rfl
    rw [setLIntegral_congr_fun measurableSet_Icc hinner]
    have hm : Measurable fun θ ↦
        ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume :=
      (hq_meas.mul hα_meas).lintegral_prod_right'
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume
      (ENNReal.measurable_ofReal.comp hπ_meas) hm measurableSet_Icc
  have hRHS_eq : ∫⁻ θ in B, κSwapped θ A ∂μ =
      ∫⁻ θ in B, ENNReal.ofReal (π θ) *
        ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ∂volume := by
    have hinner : ∀ θ ∈ B, κSwapped θ A =
        ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume := fun θ hθ ↦ by
      have hnot : θ ∉ A := fun hA ↦ by linarith [hθ.1, hA.2]
      rw [acceptRejectKernel_apply' P hα_meas θ measurableSet_Icc,
        Set.indicator_of_notMem hnot, zero_mul, add_zero]
      dsimp only [P]
      rw [proposalDensityKernel_apply volume hq_meas θ,
        setLIntegral_withDensity_eq_setLIntegral_mul volume hq_meas.of_uncurry_left
          hα_meas.of_uncurry_left measurableSet_Icc]
      rfl
    rw [setLIntegral_congr_fun measurableSet_Icc hinner]
    have hm : Measurable fun θ ↦
        ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume :=
      (hq_meas.mul hα_meas).lintegral_prod_right'
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume
      (ENNReal.measurable_ofReal.comp hπ_meas) hm measurableSet_Icc
  let I : ℝ≥0∞ := ∫⁻ y in B, ENNReal.ofReal (π y)
  have hLHS_ge : ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I ≤ ∫⁻ θ in A, κSwapped θ B ∂μ := by
    rw [hLHS_eq]
    have hpull : ∀ θ ∈ A,
        ENNReal.ofReal (π θ) *
            ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ≥
          ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I := fun θ hθ ↦ by
      calc ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I
          = ∫⁻ θ' in B, ENNReal.ofReal ((1 / 2) * Real.exp (-1)) *
              ENNReal.ofReal (π θ') ∂volume :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ θ' in B, ENNReal.ofReal (π θ) *
              (ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ') ∂volume := by
            refine setLIntegral_mono' measurableSet_Icc fun θ' hθ' ↦ ?_
            have hπ_le : π θ' ≤ π θ := by
              dsimp [π]
              rw [abs_of_nonneg (by linarith [hθ'.1]), abs_of_nonneg (by linarith [hθ.1])]
              have : -θ' ≤ -θ := by linarith [hθ.2, hθ'.1]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (by norm_num)
            have hq_c_pos : 0 < q_P θ (T_inv θ) := by rw [hq_self]; positivity
            have hden_pos : 0 < π θ * q_P θ (T_inv θ) := mul_pos (hπ_pos θ) hq_c_pos
            have hden_ne0 : ENNReal.ofReal (π θ * q_P θ (T_inv θ)) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr hden_pos).ne'
            have hratio_le : ENNReal.ofReal (π θ' * q_P θ' (T_inv θ')) /
                ENNReal.ofReal (π θ * q_P θ (T_inv θ)) ≤ 1 := by
              rw [ENNReal.div_le_iff_le_mul (Or.inl hden_ne0) (Or.inl ENNReal.ofReal_ne_top),
                one_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hq_self θ', hq_self θ]
              exact mul_le_mul_of_nonneg_right hπ_le (by positivity)
            have hα_eq : αSwapped θ θ' = ENNReal.ofReal (π θ') / ENNReal.ofReal (π θ) := by
              dsimp [αSwapped]
              rw [ite_eq_right_iff.mpr fun h ↦ (hden_ne0 h).elim, min_eq_right hratio_le,
                hq_self θ', hq_self θ, ENNReal.ofReal_mul (hπ_pos θ').le,
                ENNReal.ofReal_mul (hπ_pos θ).le,
                ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
                  ENNReal.ofReal_ne_top]
            have hmul_α : ENNReal.ofReal (π θ) * αSwapped θ θ' = ENNReal.ofReal (π θ') := by
              rw [hα_eq, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (hπ_pos θ)).ne'
                ENNReal.ofReal_ne_top]
            have hq_ge : ENNReal.ofReal ((1 / 2) * Real.exp (-1)) ≤
                ENNReal.ofReal (q_P θ (T_inv θ')) := by
              refine ENNReal.ofReal_le_ofReal ?_
              dsimp [q_P, T_inv]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have h1 : θ' - 1 - (θ + 1) ≤ 1 := by linarith [hθ.1, hθ'.2]
              have h2 : -1 ≤ θ' - 1 - (θ + 1) := by linarith [hθ.2, hθ'.1]
              linarith [abs_le.mpr ⟨h2, h1⟩]
            calc ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * ENNReal.ofReal (π θ')
                = ENNReal.ofReal (π θ') * ENNReal.ofReal ((1 / 2) * Real.exp (-1)) :=
                  mul_comm _ _
              _ ≤ (ENNReal.ofReal (π θ) * αSwapped θ θ') * ENNReal.ofReal (q_P θ (T_inv θ')) := by
                  rw [hmul_α]
                  exact mul_le_mul_right hq_ge _
              _ = ENNReal.ofReal (π θ) * (ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ') := by
                  ring
        _ = ENNReal.ofReal (π θ) *
              ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I
        = ∫⁻ _ in A, ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I := by
            rw [setLIntegral_const, show volume A = 1 by simp [A, Real.volume_Icc], mul_one]
      _ ≤ ∫⁻ θ in A, ENNReal.ofReal (π θ) *
            ∫⁻ θ' in B, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ∂volume :=
          setLIntegral_mono' measurableSet_Icc hpull
  have hRHS_le : ∫⁻ θ in B, κSwapped θ A ∂μ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-3)) * I := by
    rw [hRHS_eq]
    have hpull : ∀ θ ∈ B,
        ENNReal.ofReal (π θ) *
            ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ≤
          ENNReal.ofReal (π θ) * ENNReal.ofReal ((1 / 2) * Real.exp (-3)) := fun θ hθ ↦ by
      refine mul_le_mul_right ?_ _
      calc ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume
          ≤ ∫⁻ _ in A, ENNReal.ofReal ((1 / 2) * Real.exp (-3)) := by
            refine setLIntegral_mono' measurableSet_Icc fun θ' hθ' ↦ ?_
            have hπ_le : π θ ≤ π θ' := by
              dsimp [π]
              rw [abs_of_nonneg (by linarith [hθ.1]), abs_of_nonneg (by linarith [hθ'.1])]
              have : -θ ≤ -θ' := by linarith [hθ.1, hθ'.2]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (by norm_num)
            have hq_c_pos : 0 < q_P θ (T_inv θ) := by rw [hq_self]; positivity
            have hden_pos : 0 < π θ * q_P θ (T_inv θ) := mul_pos (hπ_pos θ) hq_c_pos
            have hden_ne0 : ENNReal.ofReal (π θ * q_P θ (T_inv θ)) ≠ 0 :=
              (ENNReal.ofReal_pos.mpr hden_pos).ne'
            have hratio_ge : 1 ≤ ENNReal.ofReal (π θ' * q_P θ' (T_inv θ')) /
                ENNReal.ofReal (π θ * q_P θ (T_inv θ)) := by
              rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne0) (Or.inl ENNReal.ofReal_ne_top),
                one_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hq_self θ', hq_self θ]
              exact mul_le_mul_of_nonneg_right hπ_le (by positivity)
            have hα_eq : αSwapped θ θ' = 1 := by
              dsimp [αSwapped]
              rw [ite_eq_right_iff.mpr fun h ↦ (hden_ne0 h).elim, min_eq_left hratio_ge]
            rw [hα_eq, mul_one]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [q_P, T_inv]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hsub : θ' - 1 - (θ + 1) ≤ -3 := by linarith [hθ.1, hθ'.2]
            have habs : 3 ≤ |θ' - 1 - (θ + 1)| := by
              linarith [neg_le_abs (θ' - 1 - (θ + 1))]
            linarith
        _ = ENNReal.ofReal ((1 / 2) * Real.exp (-3)) := by
            rw [setLIntegral_const, show volume A = 1 by simp [A, Real.volume_Icc], mul_one]
    calc ∫⁻ θ in B, ENNReal.ofReal (π θ) *
            ∫⁻ θ' in A, ENNReal.ofReal (q_P θ (T_inv θ')) * αSwapped θ θ' ∂volume ∂volume
        ≤ ∫⁻ θ in B, ENNReal.ofReal (π θ) * ENNReal.ofReal ((1 / 2) * Real.exp (-3)) :=
          setLIntegral_mono' measurableSet_Icc hpull
      _ = ENNReal.ofReal ((1 / 2) * Real.exp (-3)) * I := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  have hvolB : volume B = 1 := by simp only [B, Real.volume_Icc]; norm_num
  have hI_pos : 0 < I := by
    have hlow : ENNReal.ofReal ((1 / 2) * Real.exp (-3)) ≤ I := by
      have : ENNReal.ofReal ((1 / 2) * Real.exp (-3)) =
          ∫⁻ _ in B, ENNReal.ofReal ((1 / 2) * Real.exp (-3)) := by
        rw [setLIntegral_const, hvolB, mul_one]
      rw [this]
      refine setLIntegral_mono' measurableSet_Icc fun θ hθ ↦ ENNReal.ofReal_le_ofReal ?_
      dsimp [π]
      rw [abs_of_nonneg (by linarith [hθ.1])]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hθ.2])) (by norm_num)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hlow
  have hI_top : I ≠ ⊤ := by
    have hup : I ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-2)) := by
      calc I ≤ ∫⁻ _ in B, ENNReal.ofReal ((1 / 2) * Real.exp (-2)) := by
            refine setLIntegral_mono' measurableSet_Icc fun θ hθ ↦ ENNReal.ofReal_le_ofReal ?_
            dsimp [π]
            rw [abs_of_nonneg (by linarith [hθ.1])]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hθ.1]))
              (by norm_num)
        _ = ENNReal.ofReal ((1 / 2) * Real.exp (-2)) := by
            rw [setLIntegral_const, hvolB, mul_one]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlt : ENNReal.ofReal ((1 / 2) * Real.exp (-3)) * I <
      ENNReal.ofReal ((1 / 2) * Real.exp (-1)) * I := by
    rw [mul_comm _ I, mul_comm (ENNReal.ofReal ((1 / 2) * Real.exp (-1))) I]
    refine ENNReal.mul_lt_mul_right hI_pos.ne' hI_top ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)
  exact hlt.not_ge ((hLHS_ge.trans (le_of_eq heq)).trans hRHS_le)

/-- Counterexample for `\label{alg:IAGMCMC}`: even for a smooth strictly positive normalized
proposal `q_P` and a volume-preserving linear shear diffeomorphism `T_M` on `ℝ²`
(`|\det DT_M| = 1`), applying `T_M` before `q_P` (`P ∘ T_M`) yields a strictly different
proposal kernel from `Q = T_M ∘ P` (`geoProposalKernel`). -/
theorem erratum_alg_IAGMCMC_order :
    let q_P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x y ↦ TauCeti.Probability.multivariateGaussianPDFReal x 1 y
    let T_M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, x 1 + x 0]
    (∀ x, ∫⁻ y, ENNReal.ofReal (q_P x y) ∂volume = 1) ∧
      (∀ x y, 0 < q_P x y) ∧
      Function.Bijective T_M ∧
      (∀ x, |LinearMap.det (fderiv ℝ T_M x).toLinearMap| = 1) ∧
      iaGeometricProposalKernel volume q_P T_M ≠
        geoProposalKernel
          (proposalDensityKernel volume fun a b ↦ ENNReal.ofReal (q_P a b)) T_M := by
  dsimp only
  let q_P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ TauCeti.Probability.multivariateGaussianPDFReal x 1 y
  let T_M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, x 1 + x 0]
  have h1pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hq_norm : ∀ x, ∫⁻ y, ENNReal.ofReal (q_P x y) ∂volume = 1 := fun x ↦ by
    have hlaw := TauCeti.Probability.multivariateGaussian_eq_withDensity h1pd x
    have h1 : (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x 1)) Set.univ =
        1 := by rw [← hlaw, measure_univ]
    simpa [withDensity_apply _ MeasurableSet.univ,
      TauCeti.Probability.multivariateGaussianPDF_def, q_P] using h1
  have hq_pos : ∀ x y, 0 < q_P x y := fun x y ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos h1pd.det_pos x y
  have hq_eq : ∀ x y,
      q_P x y = (2 * Real.pi)⁻¹ * Real.exp (-((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) / 2) := by
    intro x y
    dsimp only [q_P]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, inv_one]
    have h2pi : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hlin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (y - x) = y - x := by
      simp
    have hinn : ⟪y - x, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (y - x)⟫_ℝ =
        (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
      rw [hlin, PiLp.inner_apply, Fin.sum_univ_two]
      simp [sq]
    rw [h2pi, Real.one_rpow, mul_one, hinn]
  have hq_meas : Measurable (Function.uncurry q_P) := by
    have heq : Function.uncurry q_P = fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi)⁻¹ * Real.exp (-((p.2 0 - p.1 0) ^ 2 + (p.2 1 - p.1 1) ^ 2) / 2) := by
      ext ⟨x, y⟩; exact hq_eq x y
    rw [heq]
    have hx0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp measurable_fst
    have hx1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp measurable_fst
    have hy0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp measurable_snd
    have hy1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp measurable_snd
    exact measurable_const.mul
      (((((hy0.sub hx0).pow_const 2).add ((hy1.sub hx1).pow_const 2)).neg.div_const 2).exp)
  let T_inv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, x 1 - x 0]
  let L_T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := T_M
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp [T_M]; ring
      map_smul' := fun r v ↦ by ext k; fin_cases k <;> simp [T_M]; ring
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun k ↦ by
        fin_cases k
        · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.add
            (EuclideanSpace.proj (0 : Fin 2)).continuous) }
  have hinvL : ∀ x, T_inv (T_M x) = x := fun x ↦ by
    ext k; fin_cases k <;> simp [T_M, T_inv]
  have hinvR : ∀ x, T_M (T_inv x) = x := fun x ↦ by
    ext k; fin_cases k <;> simp [T_M, T_inv]
  have hT_bij : Function.Bijective T_M :=
    Function.bijective_iff_has_inverse.mpr ⟨T_inv, hinvL, hinvR⟩
  have hdiff : ∀ x, HasFDerivAt T_M L_T x := fun x ↦ L_T.hasFDerivAt
  have hdet_L : |LinearMap.det L_T.toLinearMap| = 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hm : ∀ i j : Fin 2, LinearMap.toMatrix b b L_T.toLinearMap i j =
        (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1
          else if i = 1 ∧ j = 1 then 1 else 0) := fun i j ↦ by
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [b, L_T, T_M]
    simp [hm]
  have hT_det : ∀ x, |LinearMap.det (fderiv ℝ T_M x).toLinearMap| = 1 := fun x ↦ by
    rw [(hdiff x).fderiv]; exact hdet_L
  refine ⟨hq_norm, hq_pos, hT_bij, hT_det, fun heq ↦ ?_⟩
  have hT_meas : Measurable T_M := L_T.continuous.measurable
  have hT_inv_meas : Measurable T_inv :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k
      · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
      · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.sub
          (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)
  have hq_enn : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a b)) :=
    ENNReal.measurable_ofReal.comp hq_meas
  have hq_inv_enn : Measurable (Function.uncurry fun a b ↦ ENNReal.ofReal (q_P a (T_inv b))) :=
    ENNReal.measurable_ofReal.comp
      (hq_meas.comp (measurable_fst.prodMk (hT_inv_meas.comp measurable_snd)))
  let S : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![1, 3 / 2] ![3 / 2, 2]
  have hS_meas : MeasurableSet S := measurableSet_coordBox _ _
  have h0 := congrArg (fun κ : Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
    κ 0 S) heq
  have hgeo := geoProposalKernel_eq_proposalDensityKernel hq_meas hT_meas
    hT_bij hinvL hinvR hdiff (fun _ ↦ hdet_L)
  rw [iaGeometricProposalKernel_apply volume hq_meas hT_meas 0,
    show T_M 0 = 0 by ext k; fin_cases k <;> simp [T_M],
    proposalDensityKernel_apply' volume hq_enn 0 S,
    hgeo, proposalDensityKernel_apply' volume hq_inv_enn 0 S] at h0
  let I₁ := ∫⁻ z in S, ENNReal.ofReal (q_P 0 z) ∂volume
  let I₂ := ∫⁻ z in S, ENNReal.ofReal (q_P 0 (T_inv z)) ∂volume
  have hI_le : I₁ ≤ ENNReal.ofReal (Real.exp (-3 / 4)) * I₂ := by
    rw [show ENNReal.ofReal (Real.exp (-3 / 4)) * I₂ =
        ∫⁻ z in S, ENNReal.ofReal (Real.exp (-3 / 4)) * ENNReal.ofReal (q_P 0 (T_inv z)) ∂volume
      from (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm]
    refine setLIntegral_mono' hS_meas fun z hz ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hz0 : 1 ≤ z 0 ∧ z 0 ≤ 3 / 2 := by
      simpa [S, Matrix.cons_val_zero] using (mem_coordBox_iff ![1, 3 / 2] ![3 / 2, 2] z).mp hz 0
    have hz1 : 3 / 2 ≤ z 1 ∧ z 1 ≤ 2 := by
      simpa [S, Matrix.cons_val_one] using (mem_coordBox_iff ![1, 3 / 2] ![3 / 2, 2] z).mp hz 1
    rw [hq_eq 0 z, hq_eq 0 (T_inv z)]
    have hT0 : T_inv z 0 = z 0 := rfl
    have hT1 : T_inv z 1 = z 1 - z 0 := rfl
    simp only [PiLp.zero_apply, sub_zero, hT0, hT1]
    have hexp_le : -((z 0) ^ 2 + (z 1) ^ 2) / 2 ≤
        (-3 / 4) + (-((z 0) ^ 2 + (z 1 - z 0) ^ 2) / 2) := by
      nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]
    calc (2 * Real.pi)⁻¹ * Real.exp (-((z 0) ^ 2 + (z 1) ^ 2) / 2)
        ≤ (2 * Real.pi)⁻¹ * Real.exp ((-3 / 4) + (-((z 0) ^ 2 + (z 1 - z 0) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = Real.exp (-3 / 4) *
            ((2 * Real.pi)⁻¹ * Real.exp (-((z 0) ^ 2 + (z 1 - z 0) ^ 2) / 2)) := by
          rw [Real.exp_add]; ring
  have hS_vol : volume S = ENNReal.ofReal (1 / 4) := by
    rw [show S = coordBox ![1, 3 / 2] ![3 / 2, 2] from rfl, volume_coordBox_eq, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hI₂_pos : 0 < I₂ := by
    have hlow : ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-2)) * ENNReal.ofReal (1 / 4) ≤ I₂ := by
      rw [← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      have hz0 : 1 ≤ z 0 ∧ z 0 ≤ 3 / 2 := by
        simpa [S, Matrix.cons_val_zero] using (mem_coordBox_iff ![1, 3 / 2] ![3 / 2, 2] z).mp hz 0
      have hz1 : 3 / 2 ≤ z 1 ∧ z 1 ≤ 2 := by
        simpa [S, Matrix.cons_val_one] using (mem_coordBox_iff ![1, 3 / 2] ![3 / 2, 2] z).mp hz 1
      rw [hq_eq 0 (T_inv z)]
      have hT0 : T_inv z 0 = z 0 := rfl
      have hT1 : T_inv z 1 = z 1 - z 0 := rfl
      simp only [PiLp.zero_apply, sub_zero, hT0, hT1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hz0.1, hz0.2, hz1.1, hz1.2]
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hlow
  have hI₂_top : I₂ ≠ ⊤ := by
    have hup : I₂ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (1 / 4) := by
      rw [← hS_vol, ← setLIntegral_const]
      refine setLIntegral_mono' hS_meas fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
      rw [hq_eq 0 (T_inv z)]
      have hexp : Real.exp (-((T_inv z 0 - 0) ^ 2 + (T_inv z 1 - 0) ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) zero_le_two)
      simpa using mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hup
  have hlt : ENNReal.ofReal (Real.exp (-3 / 4)) * I₂ < 1 * I₂ := by
    rw [mul_comm _ I₂, mul_comm 1 I₂]
    refine ENNReal.mul_lt_mul_right hI₂_pos.ne' hI₂_top ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  rw [one_mul] at hlt
  exact (hI_le.trans_lt hlt).ne h0

/-! ### 3. Local-vs-Global Fiber Graph in `\label{lem:3.2}` -/

/-- Counterexample for `\label{lem:3.2}`: all hypotheses of `exists_local_graph_of_regular`
hold for `ξ(θ₀, θ₁) = θ₁² - θ₀` at `θ* = (1, 1)`, yet no global-in-`V` (`U ×ˢ Set.univ`) graph
identity holds because both `(1, 1)` and `(1, -1)` lie on the same `c = 0` fiber over `1 ∈ U`. -/
theorem erratum_lem_3_2_global_fiber :
    let hq : 1 ≤ 2 := by omega
    let σ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
    let ξ : RationalCombinationMap 2 1 :=
      ⟨![MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0], ![1]⟩
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    θStar ∈ identifiableLevelSet ξ Θ c ∧ θStar ∈ interior Θ ∧ θStar ∈ ξ.regularDomain ∧
      (depDeriv hq σ (levelSetPoly ξ c) θStar).IsInvertible ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin 1)))
        (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        IsOpen U → ((partitionEquiv hq σ).symm θStar).1 ∈ U →
        (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩ (U ×ˢ Set.univ) ≠
          {p | p.1 ∈ U ∧ p.2 = g p.1} := by
  intro hq σ ξ Θ c θStar
  have hmem : θStar ∈ identifiableLevelSet ξ Θ c := by
    refine ⟨mem_univ _, ?_⟩
    ext j; fin_cases j
    simp [ξ, c, evalPoly_apply, θStar]
  have hint : θStar ∈ interior Θ := by simp [Θ]
  have hreg : θStar ∈ ξ.regularDomain := fun j ↦ by
    fin_cases j; simp [ξ, evalPoly_apply]
  have hinv : (depDeriv hq σ (levelSetPoly ξ c) θStar).IsInvertible := by
    rw [isInvertible_depDeriv_iff_det_ne_zero]
    have hF : levelSetPoly ξ c = fun θ : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦ θ 1 * θ 1 - θ 0) := by
      ext θ j; fin_cases j
      simp [levelSetPoly_apply, evalPoly_apply, ξ, c, sq]
    let dF : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi (fun _ : Fin 1 ↦
          (θStar 1 • EuclideanSpace.proj 1 + θStar 1 • EuclideanSpace.proj 1) -
            EuclideanSpace.proj 0)
    have hfd : HasFDerivAt (levelSetPoly ξ c) dF θStar := by
      rw [hF]
      have hcomp := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := θStar)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := θStar))).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := θStar))
      exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
        θStar (hasFDerivAt_pi.mpr fun _ ↦ hcomp)
    have hdet : (depJacMatrix hq σ (levelSetPoly ξ c) θStar).det = 2 := by
      rw [Matrix.det_fin_one, depJacMatrix_apply, jacobianMatrix_apply, hfd.fderiv]
      have hidx : partitionIndexEquiv hq σ (Sum.inr 0) = (1 : Fin 2) := by
        rw [partitionIndexEquiv_def]; rfl
      rw [hidx]
      simp [dF, θStar]
      norm_num
    rw [hdet]; norm_num
  refine ⟨hmem, hint, hreg, hinv, fun U g _ hxU hgraph ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := ((partitionEquiv hq σ).symm θStar).1
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let y₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hx₀_0 : x₀ 0 = 1 := by
    have hidx0 : partitionIndexEquiv hq σ (Sum.inl 0) = (0 : Fin 2) := by
      rw [partitionIndexEquiv_def]; rfl
    dsimp only [x₀]
    rw [partitionEquiv_symm_fst, partitionEquivL2_symm_fst_apply, hidx0]
    simp [θStar]
  have hp_mem : ∀ y ∈ ({y₁, y₂} : Set (EuclideanSpace ℝ (Fin 1))),
      (x₀, y) ∈ (partitionEquiv hq σ) ⁻¹' identifiableLevelSet ξ Θ c ∩ (U ×ˢ Set.univ) := by
    intro y hy
    refine ⟨⟨mem_univ _, ?_⟩, hxU, mem_univ _⟩
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hy0 : y 0 = 1 ∨ y 0 = -1 := by
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he0 : partitionEquiv hq σ (x₀, y) 0 = 1 := by
      have h0 : (partitionIndexEquiv hq σ).symm 0 = Sum.inl 0 := by
        rw [Equiv.symm_apply_eq, partitionIndexEquiv_def]; rfl
      rw [partitionEquiv_apply, partitionEquivL2_apply, h0]
      exact hx₀_0
    have he1 : partitionEquiv hq σ (x₀, y) 1 = y 0 := by
      have h1 : (partitionIndexEquiv hq σ).symm 1 = Sum.inr 0 := by
        rw [Equiv.symm_apply_eq, partitionIndexEquiv_def]; rfl
      rw [partitionEquiv_apply, partitionEquivL2_apply, h1]
      rfl
    simp only [RationalCombinationMap.eval_apply, evalPoly_apply, ξ, c, Matrix.cons_val_zero,
      map_sub, map_pow, MvPolynomial.eval_X, map_one, div_one, PiLp.zero_apply, he0, he1]
    rcases hy0 with h | h <;> rw [h] <;> norm_num
  have h1 := hp_mem y₁ (Or.inl rfl)
  have h2 := hp_mem y₂ (Or.inr rfl)
  rw [hgraph] at h1 h2
  have heq_y : y₁ = y₂ := h1.2.trans h2.2.symm
  have h0_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq_y
  dsimp only [y₁, y₂] at h0_eq
  norm_num at h0_eq

/-! ### 4. Example 2 Independent-Coordinate Gram Matrix Singularity -/

/-- Counterexample for Example 2: when `d - q > q` (`d = 3, q = 1`), the independent-block
Jacobian is `1 × 2`, so `G(θ') = (D_I F_c(θ'))ᵀ (D_I F_c(θ'))` is singular (`det = 0`, not
positive definite) even at regular points. -/
theorem erratum_ex2_indepGram_singular :
    let hq : 1 ≤ 3 := by omega
    let σ : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
    let ξ : RationalCombinationMap 3 1 :=
      ⟨![MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2], ![1]⟩
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let θ' : EuclideanSpace ℝ (Fin 3) := 0
    let G := indepGramMatrix hq σ (levelSetPoly ξ c) θ'
    G.det = 0 ∧ ¬ G.PosDef ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ star v ⬝ᵥ (G *ᵥ v) = 0 := by
  intro hq σ ξ c θ' G
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun _ : Fin 1 ↦
        EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2)
  have hF : levelSetPoly ξ c = ⇑L := by
    ext θ j; fin_cases j
    simp [L, levelSetPoly_apply, evalPoly_apply, ξ, c, add_assoc]
  have hfd : fderiv ℝ (levelSetPoly ξ c) θ' = L := by
    rw [hF]; exact L.hasFDerivAt.fderiv
  have hJ : ∀ i : Fin 2, indepJacMatrix hq σ (levelSetPoly ξ c) θ' 0 i = 1 := fun i ↦ by
    rw [indepJacMatrix_apply, jacobianMatrix_apply, hfd]
    have hidx : partitionIndexEquiv hq σ (Sum.inl i) = Fin.castAdd 1 i := by
      rw [partitionIndexEquiv_def]; fin_cases i <;> rfl
    rw [hidx]
    fin_cases i <;> simp [L]
  have hG : ∀ i j : Fin 2, G i j = 1 := fun i j ↦ by
    dsimp [G]
    rw [indepGramMatrix_def, Matrix.mul_apply, Fin.sum_univ_one]
    rw [Matrix.transpose_apply, hJ i, hJ j, mul_one]
  have hdet : G.det = 0 := by
    rw [Matrix.det_fin_two, hG 0 0, hG 1 1, hG 0 1, hG 1 0]
    norm_num
  refine ⟨hdet, fun hpd ↦ hpd.det_pos.ne' hdet, ![1, -1], ?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 0
    norm_num at h0
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hG]
    norm_num

/-! ### 5. Section 3.2.3 Omitted Coarea Jacobian Factor -/

/-- Counterexample for Section 3.2.3: when `ξ(θ₀, θ₁) = 2 θ₀`, the coarea Jacobian is
`J_ξ(θ) = 2 ≠ 1`, so omitting `J_ξ` gives the Hausdorff integral `∫_{M_c} π̃ dH^1 = 1` instead of
the true unnormalized marginal `π̃_C(c) = ∫_{M_c} π̃ / J_ξ dH^1 = 1 / 2`. -/
theorem erratum_sec3_2_3_omitted_jacobian :
    let ξ : RationalCombinationMap 2 1 := ⟨![2 * MvPolynomial.X 0], ![1]⟩
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := coordBox ![0, 0] ![1, 1]
    let tildePi : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let c₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    unnormalizedMarginal ξ tildePi Θ c₀ = 1 / 2 ∧
      (∫ θ in identifiableLevelSet ξ Θ c₀, tildePi θ ∂μHE[1]) = 1 ∧
      unnormalizedMarginal ξ tildePi Θ c₀ ≠
        ∫ θ in identifiableLevelSet ξ Θ c₀, tildePi θ ∂μHE[1] := by
  intro ξ Θ tildePi c₀
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 / 2, t]
  have hγ_iso : Isometry γ := by
    rw [isometry_iff_dist_eq]
    intro t₁ t₂
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Real.dist_eq, sq_abs]
    simp [γ, Fin.sum_univ_two]
  have himg : identifiableLevelSet ξ Θ c₀ = γ '' Icc (0 : ℝ) 1 := by
    ext θ
    dsimp only [Θ]
    simp only [mem_identifiableLevelSet_iff, mem_coordBox_iff, mem_image, mem_Icc,
      PiLp.ext_iff, Fin.forall_fin_two, Fin.forall_fin_one]
    constructor
    · rintro ⟨⟨_, h1⟩, hξ⟩
      simp only [RationalCombinationMap.eval_apply, evalPoly_apply, ξ, c₀,
        Matrix.cons_val_zero, map_mul, map_ofNat, MvPolynomial.eval_X, map_one, div_one] at hξ
      refine ⟨θ 1, by simpa using h1, ?_, rfl⟩
      dsimp only [γ, Matrix.cons_val_zero]
      linarith
    · rintro ⟨t, ht, h0, h1⟩
      dsimp only [γ] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero]; rw [← h0]; norm_num
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [← h1]; exact ht
      · simp only [RationalCombinationMap.eval_apply, evalPoly_apply, ξ, c₀,
          Matrix.cons_val_zero, map_mul, map_ofNat, MvPolynomial.eval_X, map_one, div_one]
        rw [← h0]; norm_num
  have hmeas_set : MeasurableSet (identifiableLevelSet ξ Θ c₀) := by
    rw [himg]
    exact (isCompact_Icc.image hγ_iso.continuous).isClosed.measurableSet
  have hμ_set :
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) (identifiableLevelSet ξ Θ c₀) = 1 := by
    rw [himg, hγ_iso.euclideanHausdorffMeasure_image]
    have hℝ : (μHE[1] : Measure ℝ) = volume := by
      simpa [Module.finrank_self] using
        (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
    rw [hℝ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hμ_real : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
      (identifiableLevelSet ξ Θ c₀) = 1 := by
    simp [Measure.real, hμ_set]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi (fun _ : Fin 1 ↦ (2 : ℝ) • EuclideanSpace.proj 0)
  have hξ_eq : ξ.eval = ⇑L := by
    ext θ j; fin_cases j
    simp [L, RationalCombinationMap.eval_apply, evalPoly_apply, ξ]
  have hJ : ∀ θ : EuclideanSpace ℝ (Fin 2), coareaJacobian ξ.eval θ = 2 := fun θ ↦ by
    have hfd : fderiv ℝ ξ.eval θ = L := by rw [hξ_eq]; exact L.hasFDerivAt.fderiv
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi ![((2 : ℝ) • EuclideanSpace.proj 0), 0]
    have hadj : L.adjoint = R := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
        Fin.sum_univ_two, L, R, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, ContinuousLinearMap.coe_pi',
        WithLp.linearEquiv_symm_apply]
      simp [EuclideanSpace.proj]
      ring
    have hcomp : L.toLinearMap.comp L.adjoint.toLinearMap = (4 : ℝ) • LinearMap.id := by
      ext u j; fin_cases j
      rw [hadj]
      simp [L, R, EuclideanSpace.proj]
      ring
    have hsq : coareaJacobian ξ.eval θ ^ 2 = 2 ^ 2 := by
      rw [coareaJacobian_sq, hfd, hcomp, LinearMap.det_smul, LinearMap.det_id,
        finrank_euclideanSpace_fin]
      norm_num
    exact (sq_eq_sq₀ (coareaJacobian_nonneg _ _) (by norm_num)).mp hsq
  have hunnorm : unnormalizedMarginal ξ tildePi Θ c₀ = 1 / 2 := by
    rw [unnormalizedMarginal_apply]
    have hcongr : Set.EqOn (fun θ ↦ tildePi θ / coareaJacobian ξ.eval θ)
        (fun _ ↦ (1 / 2 : ℝ)) (identifiableLevelSet ξ Θ c₀) := fun θ _ ↦ by
      dsimp only [tildePi]; rw [hJ θ]
    rw [setIntegral_congr_fun hmeas_set hcongr, setIntegral_const, hμ_real]
    norm_num
  have hnaive : (∫ θ in identifiableLevelSet ξ Θ c₀, tildePi θ ∂μHE[1]) = 1 := by
    dsimp only [tildePi]; rw [setIntegral_const, hμ_real]; norm_num
  exact ⟨hunnorm, hnaive, by rw [hunnorm, hnaive]; norm_num⟩

/-! ### 6. Section 4.2 HIV Combination Typo (`λ c / N` vs `λ N / c`) -/

/-- Counterexample for Section 4.2: the true HIV identifiable combination is `λ N / c`, whereas
`λ c / N` is non-identifiable inside the `tab:HIV_param` prior box (`θ₁` and `θ₂` share all
identifiable combinations `(β, ρ, δ, c, λ N / c)` yet differ on `λ c / N`). -/
theorem erratum_sec4_2_hiv_combination_typo :
    let hivBox : Set (EuclideanSpace ℝ (Fin 6)) :=
      coordBox ![1e-6, 1e-3, 0.01, 1, 1, 100] ![1e-3, 0.1, 2, 10, 100, 5000]
    let θ₁ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![2.4e-5, 0.01, 0.5, 3, 10, 1000]
    let θ₂ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![2.4e-5, 0.01, 0.5, 3, 20, 500]
    θ₁ ∈ hivBox ∧ θ₂ ∈ hivBox ∧
      (θ₁ 0 = θ₂ 0 ∧ θ₁ 1 = θ₂ 1 ∧ θ₁ 2 = θ₂ 2 ∧ θ₁ 3 = θ₂ 3 ∧
        θ₁ 4 * θ₁ 5 / θ₁ 3 = θ₂ 4 * θ₂ 5 / θ₂ 3) ∧
      θ₁ 4 * θ₁ 3 / θ₁ 5 ≠ θ₂ 4 * θ₂ 3 / θ₂ 5 := by
  intro hivBox θ₁ θ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_coordBox_iff]; intro j; fin_cases j <;> simp [θ₁] <;> norm_num
  · rw [mem_coordBox_iff]; intro j; fin_cases j <;> simp [θ₂] <;> norm_num
  · simp [θ₁, θ₂]; norm_num
  · simp [θ₁, θ₂]; norm_num

end Papers.arxiv_2607_13243
