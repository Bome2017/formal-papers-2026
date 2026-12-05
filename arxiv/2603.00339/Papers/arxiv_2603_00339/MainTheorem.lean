module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Papers.arxiv_2603_00339.ContractionConvergence
public import Papers.arxiv_2603_00339.TraceNormCounterexample

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Passage to the Limit, Uniqueness, and Main Theorem (Sections 5–6, Theorem 2.1)

This module formalizes Sections 5 and 6 and the main theorem (Theorem 2.1) of *Laplace problem
with an exponential nonlinear boundary condition* by Jamel Benameur, Chokri Elhechmi, and Gmar
Benhenda (`arXiv:2603.00339`), under standard Lean axioms.

## Main Results

- `tendsto_nonlin_L1_gammaR`, `tendsto_robin_pairing`, `isWeakSolutionS_of_tendsto_approxSeq`:
  Section 5, `L¹(Γ_R)` convergence of `f_α(u_{k-1}) u_k → f_α(u) u` and passage to the limit
  showing that `u` solves problem `(S)`.
- `eq_of_isWeakSolutionS_on_closedBall` and `eq_of_isWeakSolutionS`: Section 6, uniqueness in
  the closed ball `‖v‖_V ≤ M_0` via the contraction bound, plus global uniqueness in `V` via
  monotonicity of `expRobinNonlin`.
- `exists_unique_isWeakSolutionS_in_closedBall` and `exists_isWeakSolutionS_and_unique`:
  Main Theorem (Theorem 2.1) establishing existence and uniqueness of the weak solution of `(S)`.
- `exists_nontrivial_isWeakSolutionS`: end-to-end non-vacuity witness producing a concrete
  nonzero solution `u ≠ 0` on `canonicalBoundaryPartition`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2603_00339

/-! ### Part 3: Section 5 — `L¹(Γ_R)` Convergence and Existence of a Solution to `(S)` -/

/-- `L¹(Γ_R)` convergence of the nonlinear boundary term (Section 5, `X_k + Y_k → 0`):
`lim_{k → ∞} ∫_{Γ_R} |f_α(u_k) u_{k+1} - f_α(u) u| dσ = 0`. -/
theorem tendsto_nonlin_L1_gammaR {P : BoundaryPartition} {D : RobinBoundaryData P}
    {uSeq : ℕ → DirichletSpace P} {u : DirichletSpace P}
    (hlim : Tendsto uSeq atTop (𝓝 u))
    (hbdd : ∀ k : ℕ, ‖uSeq k‖ ≤ constantM0 P D) (hu : ‖u‖ ≤ constantM0 P D) :
    Tendsto (fun k : ℕ ↦
      ∫ x, |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) -
        expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)|
        ∂(diskSurfaceMeasure.restrict P.Γ_R)) atTop (𝓝 0) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set M0 := constantM0 P D
  set δ := deltaParam D.α
  have hM0_pos : 0 < M0 := constantM0_pos P D
  have hδ_pos : 0 < δ := deltaParam_pos D.α
  have hC_pos : 0 < constantC P := constantC_pos P
  have hμ_fin : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.subset_univ _)).trans_lt (by
      rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)
  let σR : ℝ := (μ Set.univ).toReal
  have hσR_nn : 0 ≤ σR := ENNReal.toReal_nonneg
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hpos := P.pos_R
    have : μ Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at this
    exact hpos.ne' this
  have h1_L2 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ =
      ENNReal.ofReal (Real.sqrt σR) := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      eLpNorm_const _ (by norm_num) hμ_ne, eNorm_one, one_mul, ← ENNReal.ofReal_toReal hμ_fin.ne]
    change (ENNReal.ofReal σR) ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal (Real.sqrt σR)
    rw [show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg hσR_nn (by norm_num), Real.sqrt_eq_rpow]
  have h1_L3 : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (ENNReal.ofReal 3) μ =
      ENNReal.ofReal (σR ^ ((1 : ℝ) / 3)) := by
    rw [show ENNReal.ofReal 3 = (3 : ℝ≥0∞) by norm_num,
      eLpNorm_const _ (by norm_num) hμ_ne, eNorm_one, one_mul, ← ENNReal.ofReal_toReal hμ_fin.ne]
    change (ENNReal.ofReal σR) ^ (1 / (3 : ℝ≥0∞).toReal) = ENNReal.ofReal (σR ^ ((1 : ℝ) / 3))
    rw [show (1 / (3 : ℝ≥0∞).toReal) = (1 / 3 : ℝ) by norm_num,
      ENNReal.ofReal_rpow_of_nonneg hσR_nn (by norm_num)]
  let CX : ℝ := 2 * δ * (Real.sqrt σR * betaConst P 2 +
    δ * (expTraceIntegralBound P D M0) ^ ((1 : ℝ) / 3) * (σR ^ ((1 : ℝ) / 3)) * betaConst P 3)
  have hCX_nn : 0 ≤ CX := by
    have hβ2 := (betaConst_pos P (le_refl 2)).le
    have hβ3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
    have hI := expTraceIntegralBound_nonneg P D hM0_pos.le
    dsimp [CX]; positivity
  have hX_le : ∀ k : ℕ,
      ∫⁻ x, ‖expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1) - u) x)‖ₑ ∂μ ≤
        ENNReal.ofReal (CX * ‖uSeq (k + 1) - u‖) := fun k ↦ by
    set tk : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P (uSeq k))
    set tw : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P (uSeq (k + 1) - u))
    set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |tk x| * Real.exp (δ * |tk x|)
    have htw : AEStronglyMeasurable tw μ := (Lp.aestronglyMeasurable _).restrict
    have h1m : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) μ :=
      aestronglyMeasurable_const
    have hgm : AEStronglyMeasurable g μ :=
      (show Continuous (fun r : ℝ ↦ |r| * Real.exp (δ * |r|)) by fun_prop).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).restrict
    have hpt : ∀ x, ‖expRobinFactor D.α (tk x) * tw x‖ₑ ≤
        ENNReal.ofReal (2 * δ) *
          (‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ)) := fun x ↦ by
      have hP3 := expRobinFactor_le_bound D.hα0 D.hα1 (tk x)
      have hfpos := (expRobinFactor_pos D.hα0 D.hα1 (tk x)).le
      have hg_abs : |g x| = |tk x| * Real.exp (δ * |tk x|) := abs_of_nonneg (by positivity)
      have h1 : |expRobinFactor D.α (tk x) * tw x| ≤
          (2 * δ) * (|(1 : ℝ)| * |tw x| + δ * (|g x| * |(1 : ℝ)| * |tw x|)) := by
        rw [abs_mul, abs_of_nonneg hfpos, abs_one, hg_abs]
        calc
          expRobinFactor D.α (tk x) * |tw x|
              ≤ (2 * δ * (1 + δ * |tk x| * Real.exp (δ * |tk x|))) * |tw x| := by gcongr
          _ = (2 * δ) * (1 * |tw x| + δ * (|tk x| * Real.exp (δ * |tk x|) * 1 * |tw x|)) := by
                ring
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      simp only [Real.eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hδ_pos.le,
        ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_mul (abs_nonneg _)]
    have hm2 : AEMeasurable (fun x ↦ ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ) μ := h1m.eNorm.mul htw.eNorm
    have hm3 : AEMeasurable (fun x ↦ ‖g x‖ₑ * ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ) μ :=
      (hgm.eNorm.mul h1m.eNorm).mul htw.eNorm
    have hsum_m : AEMeasurable
        (fun x ↦ ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ)) μ :=
      hm2.add (hm3.const_mul _)
    have h2 := lintegral_enorm_mul_two_le h1m htw
    have h3 := lintegral_enorm_mul_three_le hgm h1m htw
    have hw2 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (le_refl 2) (uSeq (k + 1) - u)
    have hw3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3)
      (uSeq (k + 1) - u)
    have hg3 := eLpNorm_three_abs_mul_exp_dirichletTrace_le P D (hbdd k)
    have hβ2 : 0 ≤ betaConst P 2 := (betaConst_pos P (le_refl 2)).le
    have hβ3 : 0 ≤ betaConst P 3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
    have hI : 0 ≤ (expTraceIntegralBound P D M0) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (expTraceIntegralBound_nonneg P D hM0_pos.le) _
    calc
      ∫⁻ x, ‖expRobinFactor D.α (tk x) * tw x‖ₑ ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (2 * δ) *
              (‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ)) ∂μ :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (2 * δ) *
            (∫⁻ x, ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ ∂μ +
              ENNReal.ofReal δ * ∫⁻ x, ‖g x‖ₑ * ‖(1 : ℝ)‖ₑ * ‖tw x‖ₑ ∂μ) := by
            rw [lintegral_const_mul'' _ hsum_m, lintegral_add_left' hm2,
              lintegral_const_mul'' _ hm3]
      _ ≤ ENNReal.ofReal (2 * δ) *
            (ENNReal.ofReal (Real.sqrt σR) * ENNReal.ofReal (betaConst P 2 * ‖uSeq (k + 1) - u‖) +
              ENNReal.ofReal δ *
                (ENNReal.ofReal ((expTraceIntegralBound P D M0) ^ ((1 : ℝ) / 3)) *
                  ENNReal.ofReal (σR ^ ((1 : ℝ) / 3)) *
                  ENNReal.ofReal (betaConst P 3 * ‖uSeq (k + 1) - u‖))) := by
            gcongr
            · rw [← h1_L2]; exact h2.trans (by gcongr)
            · rw [← h1_L3]; exact h3.trans (by gcongr)
      _ = ENNReal.ofReal (CX * ‖uSeq (k + 1) - u‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [CX]; ring
  let yTerm : ℕ → ℝ := fun j ↦
    2 * ((j + 3 : ℕ) : ℝ) * (2 / ((j + 4).factorial : ℝ)) *
      ((j + 4 : ℝ) ^ (((j + 2 : ℝ) / 2))) * (constantC P) ^ (j + 2) * M0 ^ (j + 3)
  have hyTerm_summ : Summable yTerm := by
    have hs := ((summable_nat_add_iff 2).mpr
      (summable_sec5_Y_series (constantC P) M0)).mul_left (constantC P)⁻¹
    refine hs.congr fun j ↦ ?_
    dsimp only [yTerm]
    have h1 : ((j + 2 + 1 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (j + 2 + 2).factorial = (j + 4).factorial := by congr 1
    have h3 : ((j + 2 : ℕ) : ℝ) + 2 = (j + 4 : ℝ) := by push_cast; ring
    have h4 : ((j + 2 : ℕ) : ℝ) / 2 = (j + 2 : ℝ) / 2 := by push_cast; ring
    rw [h1, h2, h3, h4, mul_pow, pow_succ (constantC P) (j + 2)]
    field_simp [hC_pos.ne']
  let CY : ℝ := betaConst P 2 ^ 2 * M0 + betaConst P 3 ^ 3 * M0 ^ 2 + ∑' j : ℕ, yTerm j
  have hCY_nn : 0 ≤ CY := by
    have hβ2 := (betaConst_pos P (le_refl 2)).le
    have hβ3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
    have ht : 0 ≤ ∑' j : ℕ, yTerm j := tsum_nonneg fun j ↦ by dsimp [yTerm]; positivity
    dsimp [CY]; positivity
  have hY_le : ∀ k : ℕ,
      ∫⁻ x, ‖(expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x)) *
          (dirichletTraceL2L P u x)‖ₑ ∂μ ≤ ENNReal.ofReal (CY * ‖uSeq k - u‖) := fun k ↦ by
    set tk : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P (uSeq k))
    set tu : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P u)
    set td : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P (uSeq k - u))
    have htk : AEStronglyMeasurable tk μ := (Lp.aestronglyMeasurable _).restrict
    have htu : AEStronglyMeasurable tu μ := (Lp.aestronglyMeasurable _).restrict
    have htd : AEStronglyMeasurable td μ := (Lp.aestronglyMeasurable _).restrict
    let G1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal |taylorCoeff D.α 2| * (‖td x‖ₑ * ‖tu x‖ₑ)
    let G2 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal |taylorCoeff D.α 3| *
        (‖tk x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ + ‖tu x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ)
    let G3j : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun j x ↦
      ENNReal.ofReal (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
        (‖tk x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ + ‖tu x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ)
    have hG1_m : AEMeasurable G1 μ := aemeasurable_const.mul (htd.eNorm.mul htu.eNorm)
    have hG2_m : AEMeasurable G2 μ :=
      aemeasurable_const.mul
        (((htk.eNorm.mul htd.eNorm).mul htu.eNorm).add ((htu.eNorm.mul htd.eNorm).mul htu.eNorm))
    have hG3j_m : ∀ j : ℕ, AEMeasurable (G3j j) μ := fun j ↦
      aemeasurable_const.mul
        ((((htk.eNorm.pow_const (j + 2)).mul htu.eNorm).mul htd.eNorm).add
          (((htu.eNorm.pow_const (j + 2)).mul htu.eNorm).mul htd.eNorm))
    have hae_le : ∀ᵐ x ∂μ,
        ‖(expRobinFactor D.α (tk x) - expRobinFactor D.α (tu x)) * tu x‖ₑ ≤
          G1 x + G2 x + ∑' j : ℕ, G3j j x := by
      filter_upwards [dirichletTraceL2L_sub_ae P (uSeq k) u] with x hdx
      have hdx' : td x = tk x - tu x := hdx
      have hsub := abs_expRobinFactor_sub_le D.α (tk x) (tu x)
      have hdom := (summable_expRobinFactor_sub_tail D.α (tk x) (tu x)).mul_right |tu x|
      have habs_mul : |(expRobinFactor D.α (tk x) - expRobinFactor D.α (tu x)) * tu x| ≤
          |taylorCoeff D.α 2| * (|td x| * |tu x|) +
          |taylorCoeff D.α 3| * (|tk x| * |td x| * |tu x| + |tu x| * |td x| * |tu x|) +
          ∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
            (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x| := by
        rw [abs_mul]
        calc
          |expRobinFactor D.α (tk x) - expRobinFactor D.α (tu x)| * |tu x|
              ≤ (|taylorCoeff D.α 2| * |tk x - tu x| +
                  |taylorCoeff D.α 3| * (|tk x| + |tu x|) * |tk x - tu x| +
                  ∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
                    (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |tk x - tu x|) * |tu x| := by gcongr
          _ = |taylorCoeff D.α 2| * (|tk x - tu x| * |tu x|) +
              |taylorCoeff D.α 3| *
                (|tk x| * |tk x - tu x| * |tu x| + |tu x| * |tk x - tu x| * |tu x|) +
              (∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
                (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |tk x - tu x|) * |tu x| := by ring
          _ = |taylorCoeff D.α 2| * (|td x| * |tu x|) +
              |taylorCoeff D.α 3| * (|tk x| * |td x| * |tu x| + |tu x| * |td x| * |tu x|) +
              ∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
                (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x| := by
              rw [← tsum_mul_right, ← hdx']
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal habs_mul).trans ?_
      have htsum_nn : 0 ≤ ∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
          (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x| :=
        tsum_nonneg fun j ↦ by positivity
      rw [ENNReal.ofReal_add (by positivity) htsum_nn,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      have h1_eq : ENNReal.ofReal (|taylorCoeff D.α 2| * (|td x| * |tu x|)) = G1 x := by
        dsimp [G1]; simp only [Real.eNorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
      have h2_eq : ENNReal.ofReal (|taylorCoeff D.α 3| *
          (|tk x| * |td x| * |tu x| + |tu x| * |td x| * |tu x|)) = G2 x := by
        dsimp [G2]; simp only [Real.eNorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; congr 1
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
      have h3_eq : ENNReal.ofReal (∑' j : ℕ, |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
          (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x|) = ∑' j : ℕ, G3j j x := by
        have hdom' : Summable (fun j : ℕ ↦ |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
            (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x|) := by
          simpa only [← hdx'] using hdom
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hdom']
        congr 1; ext j; dsimp [G3j]
        have hrew : |taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ) *
            (|tk x| ^ (j + 2) + |tu x| ^ (j + 2)) * |td x| * |tu x| =
            (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
              (|tk x| ^ (j + 2) * |tu x| * |td x| + |tu x| ^ (j + 2) * |tu x| * |td x|) := by ring
        rw [hrew, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; simp only [Real.eNorm_eq_ofReal_abs]; congr 1
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (abs_nonneg _)]
        · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (abs_nonneg _)]
      rw [h1_eq, h2_eq, h3_eq]
    have hG1_le : ∫⁻ x, G1 x ∂μ ≤ ENNReal.ofReal (betaConst P 2 ^ 2 * M0 * ‖uSeq k - u‖) := by
      dsimp [G1]
      have hG1_prod : AEMeasurable (fun x ↦ ‖td x‖ₑ * ‖tu x‖ₑ) μ := htd.eNorm.mul htu.eNorm
      rw [lintegral_const_mul'' _ hG1_prod]
      have hβ2 : 0 ≤ betaConst P 2 := (betaConst_pos P (le_refl 2)).le
      have h2 := lintegral_enorm_mul_two_le htd htu
      have hd2 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (le_refl 2) (uSeq k - u)
      have hu2 := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (le_refl 2) u).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hβ2))
      have hb2 : ENNReal.ofReal |taylorCoeff D.α 2| ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (abs_taylorCoeff_two_le D.hα0 D.hα1)
      calc
        ENNReal.ofReal |taylorCoeff D.α 2| * ∫⁻ x, ‖td x‖ₑ * ‖tu x‖ₑ ∂μ
            ≤ ENNReal.ofReal 1 *
                (ENNReal.ofReal (betaConst P 2 * ‖uSeq k - u‖) *
                  ENNReal.ofReal (betaConst P 2 * M0)) := by
              gcongr; exact h2.trans (mul_le_mul' hd2 hu2)
        _ = ENNReal.ofReal (betaConst P 2 ^ 2 * M0 * ‖uSeq k - u‖) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    have hG2_le : ∫⁻ x, G2 x ∂μ ≤ ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖) := by
      dsimp [G2]
      have ha1 : AEMeasurable (fun x ↦ ‖tk x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ) μ :=
        (htk.eNorm.mul htd.eNorm).mul htu.eNorm
      have ha2 : AEMeasurable (fun x ↦ ‖tu x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ) μ :=
        (htu.eNorm.mul htd.eNorm).mul htu.eNorm
      have hsm : AEMeasurable
          (fun x ↦ ‖tk x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ + ‖tu x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ) μ := ha1.add ha2
      rw [lintegral_const_mul'' _ hsm, lintegral_add_left' ha1]
      have hβ3 : 0 ≤ betaConst P 3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
      have h3_1 := lintegral_enorm_mul_three_le htk htd htu
      have h3_2 := lintegral_enorm_mul_three_le htu htd htu
      have hk3 := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3)
        (uSeq k)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbdd k) hβ3))
      have hu3 := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3)
        u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hβ3))
      have hd3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3)
        (uSeq k - u)
      have hprod : ENNReal.ofReal (betaConst P 3 * M0) *
          ENNReal.ofReal (betaConst P 3 * ‖uSeq k - u‖) * ENNReal.ofReal (betaConst P 3 * M0) =
          ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hb3 := two_mul_abs_taylorCoeff_three_le D.hα0 D.hα1
      calc
        ENNReal.ofReal |taylorCoeff D.α 3| *
            ((∫⁻ x, ‖tk x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ ∂μ) + (∫⁻ x, ‖tu x‖ₑ * ‖td x‖ₑ * ‖tu x‖ₑ ∂μ))
            ≤ ENNReal.ofReal |taylorCoeff D.α 3| *
                (ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖) +
                  ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖)) := by
              gcongr
              · exact h3_1.trans ((mul_le_mul' (mul_le_mul' hk3 hd3) hu3).trans_eq hprod)
              · exact h3_2.trans ((mul_le_mul' (mul_le_mul' hu3 hd3) hu3).trans_eq hprod)
        _ = ENNReal.ofReal ((2 * |taylorCoeff D.α 3|) *
              (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (abs_nonneg _)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖) := by
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [show 0 ≤ betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖ by positivity]
    have hG3_le : ∫⁻ x, ∑' j : ℕ, G3j j x ∂μ ≤
        ENNReal.ofReal ((∑' j : ℕ, yTerm j) * ‖uSeq k - u‖) := by
      have htsum_eq : ∫⁻ x, ∑' j : ℕ, G3j j x ∂μ = ∑' j : ℕ, ∫⁻ x, G3j j x ∂μ :=
        lintegral_tsum hG3j_m
      rw [htsum_eq]
      have hG3j_le : ∀ j : ℕ, ∫⁻ x, G3j j x ∂μ ≤ ENNReal.ofReal (yTerm j * ‖uSeq k - u‖) :=
          fun j ↦ by
        dsimp [G3j]
        let m : ℕ := j + 3
        have hm2 : 2 ≤ m := by omega
        have hm_sub : m - 1 = j + 2 := by omega
        have hp2 : (2 : ℝ) ≤ (m + 1 : ℝ) := by
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          dsimp [m]; push_cast; linarith
        have hβm : 0 ≤ betaConst P (m + 1 : ℝ) := (betaConst_pos P hp2).le
        have ha1 : AEMeasurable (fun x ↦ ‖tk x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ) μ :=
          ((htk.eNorm.pow_const (j + 2)).mul htu.eNorm).mul htd.eNorm
        have ha2 : AEMeasurable (fun x ↦ ‖tu x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ) μ :=
          ((htu.eNorm.pow_const (j + 2)).mul htu.eNorm).mul htd.eNorm
        have hsm : AEMeasurable
            (fun x ↦ ‖tk x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ +
              ‖tu x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ) μ := ha1.add ha2
        rw [lintegral_const_mul'' _ hsm, lintegral_add_left' ha1]
        have h2_1 := lintegral_enorm_pow_mul_two_le htk htu htd hm2
        have h2_2 := lintegral_enorm_pow_mul_two_le htu htu htd hm2
        rw [hm_sub] at h2_1 h2_2
        have hk_m := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 (uSeq k)).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbdd k) hβm))
        have hu_m := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 u).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu hβm))
        have hd_m := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 (uSeq k - u)
        have hprod : (ENNReal.ofReal (betaConst P (m + 1 : ℝ) * M0)) ^ (j + 2) *
            ENNReal.ofReal (betaConst P (m + 1 : ℝ) * M0) *
            ENNReal.ofReal (betaConst P (m + 1 : ℝ) * ‖uSeq k - u‖) =
            ENNReal.ofReal (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow]; ring
        have hβ_pow : betaConst P (m + 1 : ℝ) ^ (j + 4) ≤
            ((j + 4 : ℝ) ^ (((j + 2 : ℝ) / 2))) * constantC P ^ (j + 2) := by
          have h1 := betaConst_pow_add_two_le P (show 2 ≤ j + 2 by omega)
          have heq_m : (m + 1 : ℝ) = (j + 4 : ℝ) := by dsimp [m]; push_cast; ring
          have heq2 : ((j + 2 : ℕ) : ℝ) + 2 = (j + 4 : ℝ) := by push_cast; ring
          have heq3 : ((j + 2 : ℕ) : ℝ) / 2 = (j + 2 : ℝ) / 2 := by push_cast; ring
          rw [heq_m]
          simpa only [heq2, heq3] using h1
        have hb_le := abs_taylorCoeff_le D.hα0 D.hα1 (j + 4)
        have hreal : 2 * (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
            (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖) ≤
            yTerm j * ‖uSeq k - u‖ := by
          dsimp [yTerm]
          calc
            2 * (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
                (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖)
                ≤ 2 * ((2 / ((j + 4).factorial : ℝ)) * ((j + 3 : ℕ) : ℝ)) *
                    ((((j + 4 : ℝ) ^ (((j + 2 : ℝ) / 2))) * constantC P ^ (j + 2)) *
                      M0 ^ (j + 3) * ‖uSeq k - u‖) := by gcongr
            _ = 2 * ((j + 3 : ℕ) : ℝ) * (2 / ((j + 4).factorial : ℝ)) *
                  ((j + 4 : ℝ) ^ (((j + 2 : ℝ) / 2))) * constantC P ^ (j + 2) * M0 ^ (j + 3) *
                  ‖uSeq k - u‖ := by ring
        calc
          ENNReal.ofReal (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
              ((∫⁻ x, ‖tk x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ ∂μ) +
                (∫⁻ x, ‖tu x‖ₑ ^ (j + 2) * ‖tu x‖ₑ * ‖td x‖ₑ ∂μ))
              ≤ ENNReal.ofReal (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
                  (ENNReal.ofReal
                      (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖) +
                    ENNReal.ofReal
                      (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖)) := by
                gcongr
                · exact h2_1.trans
                    ((mul_le_mul' (mul_le_mul' (pow_le_pow_left' hk_m _) hu_m) hd_m).trans_eq hprod)
                · exact h2_2.trans
                    ((mul_le_mul' (mul_le_mul' (pow_le_pow_left' hu_m _) hu_m) hd_m).trans_eq hprod)
          _ = ENNReal.ofReal (2 * (|taylorCoeff D.α (j + 4)| * ((j + 3 : ℕ) : ℝ)) *
                (betaConst P (m + 1 : ℝ) ^ (j + 4) * M0 ^ (j + 3) * ‖uSeq k - u‖)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
          _ ≤ ENNReal.ofReal (yTerm j * ‖uSeq k - u‖) := ENNReal.ofReal_le_ofReal hreal
      refine (tsum_le_tsum hG3j_le).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by dsimp [yTerm]; positivity)
        (hyTerm_summ.mul_right _), tsum_mul_right]
    have hsum_all :
        ∫⁻ x, G1 x + G2 x + ∑' j : ℕ, G3j j x ∂μ =
          ∫⁻ x, G1 x ∂μ + ∫⁻ x, G2 x ∂μ + ∫⁻ x, ∑' j : ℕ, G3j j x ∂μ := by
      have hG12_m : AEMeasurable (fun x ↦ G1 x + G2 x) μ := hG1_m.add hG2_m
      rw [lintegral_add_left' hG12_m, lintegral_add_left' hG1_m]
    calc
      ∫⁻ x, ‖(expRobinFactor D.α (tk x) - expRobinFactor D.α (tu x)) * tu x‖ₑ ∂μ
          ≤ ∫⁻ x, G1 x + G2 x + ∑' j : ℕ, G3j j x ∂μ := lintegral_mono_ae hae_le
      _ = ∫⁻ x, G1 x ∂μ + ∫⁻ x, G2 x ∂μ + ∫⁻ x, ∑' j : ℕ, G3j j x ∂μ := hsum_all
      _ ≤ ENNReal.ofReal (betaConst P 2 ^ 2 * M0 * ‖uSeq k - u‖) +
            ENNReal.ofReal (betaConst P 3 ^ 3 * M0 ^ 2 * ‖uSeq k - u‖) +
            ENNReal.ofReal ((∑' j : ℕ, yTerm j) * ‖uSeq k - u‖) :=
            add_le_add (add_le_add hG1_le hG2_le) hG3_le
      _ = ENNReal.ofReal (CY * ‖uSeq k - u‖) := by
            have hβ2 := (betaConst_pos P (le_refl 2)).le
            have hβ3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
            have ht : 0 ≤ ∑' j : ℕ, yTerm j := tsum_nonneg fun j ↦ by dsimp [yTerm]; positivity
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; dsimp [CY]; ring
  have hbound : ∀ k : ℕ,
      ∫ x, |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) -
        expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)| ∂μ ≤
        CX * ‖uSeq (k + 1) - u‖ + CY * ‖uSeq k - u‖ := fun k ↦ by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)|) μ :=
      ((((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).restrict).mul
        (Lp.aestronglyMeasurable _).restrict).sub
        (((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _).restrict).mul
          (Lp.aestronglyMeasurable _).restrict)).norm
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hmeas]
    have hae_tri : ∀ᵐ x ∂μ,
        ENNReal.ofReal |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)| ≤
          ‖expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1) - u) x)‖ₑ +
          ‖(expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
            expRobinFactor D.α (dirichletTraceL2L P u x)) *
            (dirichletTraceL2L P u x)‖ₑ := by
      filter_upwards [dirichletTraceL2L_sub_ae P (uSeq (k + 1)) u] with x hx
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x) =
          expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1) - u) x) +
          (expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
            expRobinFactor D.α (dirichletTraceL2L P u x)) *
            (dirichletTraceL2L P u x) := by rw [hx]; ring
      rw [heq]; exact abs_add_le _ _
    have hmA : AEMeasurable (fun x ↦ ‖expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
        (dirichletTraceL2L P (uSeq (k + 1) - u) x)‖ₑ) μ :=
      (((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).restrict).mul (Lp.aestronglyMeasurable _).restrict).eNorm
    have hlint : ∫⁻ x, ENNReal.ofReal |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) -
        expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)| ∂μ ≤
        ENNReal.ofReal (CX * ‖uSeq (k + 1) - u‖ + CY * ‖uSeq k - u‖) := by
      calc
        ∫⁻ x, ENNReal.ofReal |expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)| ∂μ
            ≤ ∫⁻ x, ‖expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
                (dirichletTraceL2L P (uSeq (k + 1) - u) x)‖ₑ +
              ‖(expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
                expRobinFactor D.α (dirichletTraceL2L P u x)) *
                (dirichletTraceL2L P u x)‖ₑ ∂μ := lintegral_mono_ae hae_tri
        _ = (∫⁻ x, ‖expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
              (dirichletTraceL2L P (uSeq (k + 1) - u) x)‖ₑ ∂μ) +
            (∫⁻ x, ‖(expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
              expRobinFactor D.α (dirichletTraceL2L P u x)) *
              (dirichletTraceL2L P u x)‖ₑ ∂μ) := lintegral_add_left' hmA _
        _ ≤ ENNReal.ofReal (CX * ‖uSeq (k + 1) - u‖) + ENNReal.ofReal (CY * ‖uSeq k - u‖) :=
              add_le_add (hX_le k) (hY_le k)
        _ = ENNReal.ofReal (CX * ‖uSeq (k + 1) - u‖ + CY * ‖uSeq k - u‖) :=
              (ENNReal.ofReal_add (mul_nonneg hCX_nn (norm_nonneg _))
                (mul_nonneg hCY_nn (norm_nonneg _))).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hCX_nn (norm_nonneg _))
        (mul_nonneg hCY_nn (norm_nonneg _))))
  have hzero : Tendsto (fun k : ℕ ↦ CX * ‖uSeq (k + 1) - u‖ + CY * ‖uSeq k - u‖) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k : ℕ ↦ ‖uSeq k - u‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hlim.sub (tendsto_const_nhds (x := u))).norm
    have hnorm1 : Tendsto (fun k : ℕ ↦ ‖uSeq (k + 1) - u‖) atTop (𝓝 0) :=
      hnorm0.comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero, add_zero] using (hnorm1.const_mul CX).add (hnorm0.const_mul CY)
  exact squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound hzero

private lemma robinBilinearBound_mono (P : BoundaryPartition) (D : RobinBoundaryData P)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    robinBilinearBound P D M₁ ≤ robinBilinearBound P D M₂ := by
  have hM₂ : 0 ≤ M₂ := hM₁.trans hM
  have hI_le : expTraceIntegralBound P D M₁ ≤ expTraceIntegralBound P D M₂ := by
    rw [expTraceIntegralBound_apply, expTraceIntegralBound_apply]
    have hC := curlyC_pos.le
    have hT := (traceOpNorm_pos P).le
    have hδ := (deltaParam_pos D.α).le
    have htsum_le :
        ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M₁) ^ n ≤
          ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M₂) ^ n :=
      (summable_aCoeff_mul_pow _).tsum_le_tsum (fun n ↦ by
        rw [aCoeff_apply]; gcongr) (summable_aCoeff_mul_pow _)
    have htsum_nn :
        0 ≤ ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M₁) ^ n :=
      tsum_nonneg fun n ↦ by rw [aCoeff_apply]; positivity
    gcongr
  rw [robinBilinearBound_apply, robinBilinearBound_apply]
  have hδ := (deltaParam_pos D.α).le
  have hφ := norm_nonneg D.φ_R
  have hβ3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
  have hI1 := expTraceIntegralBound_nonneg P D hM₁
  gcongr

/-- Passage to the limit in the nonlinear Robin boundary pairing for every test function `v ∈ V`
(Section 5). -/
theorem tendsto_robin_pairing {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) {uSeq : ℕ → DirichletSpace P} {u : DirichletSpace P}
    (hlim : Tendsto uSeq atTop (𝓝 u))
    (hbdd : ∀ k : ℕ, ‖uSeq k‖ ≤ constantM0 P D) (hu : ‖u‖ ≤ constantM0 P D)
    (v : DirichletSpace P) :
    Tendsto (fun k : ℕ ↦
      ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
        (dirichletTraceL2L P (uSeq (k + 1)) x) * (dirichletTraceL2L P v x)
        ∂(diskSurfaceMeasure.restrict P.Γ_R)) atTop
      (𝓝 (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P u x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
        ∂(diskSurfaceMeasure.restrict P.Γ_R))) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set M0 := constantM0 P D
  rw [Metric.tendsto_nhds]
  have hdiff_le : ∀ k : ℕ,
      dist (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
          (dirichletTraceL2L P (uSeq (k + 1)) x) * (dirichletTraceL2L P v x) ∂μ)
        (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P u x) *
          (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x) ∂μ) ≤
        robinBilinearBound P D M0 * ‖uSeq (k + 1) - u‖ * ‖v‖ + ξ * ‖uSeq k - u‖ * ‖v‖ := fun k ↦ by
    rw [Real.dist_eq]
    have hint1 := integrable_robin_kernel P D (uSeq k) (uSeq (k + 1)) v
    have hint2 := integrable_robin_kernel P D u u v
    have hintA := integrable_robin_kernel P D (uSeq k) (uSeq (k + 1) - u) v
    have hintB : Integrable (fun x ↦ phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
          expRobinFactor D.α (dirichletTraceL2L P u x)) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)) μ :=
      ((integrable_robin_kernel P D (uSeq k) u v).sub hint2).congr
        (ae_of_all _ fun x ↦ by dsimp [Pi.sub_apply]; ring)
    have hsplit :
        (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1)) x) * (dirichletTraceL2L P v x) ∂μ) -
          (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P u x) *
            (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x) ∂μ) =
        (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
            (dirichletTraceL2L P (uSeq (k + 1) - u) x) * (dirichletTraceL2L P v x) ∂μ) +
          (∫ x, phiRVal P D x *
            (expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) -
              expRobinFactor D.α (dirichletTraceL2L P u x)) *
            (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x) ∂μ) := by
      rw [← integral_sub hint1 hint2, ← integral_add hintA hintB]
      refine integral_congr_ae ?_
      filter_upwards [dirichletTraceL2L_sub_ae P (uSeq (k + 1)) u] with x hx
      rw [hx]; ring
    rw [hsplit]
    have hA : |∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
        (dirichletTraceL2L P (uSeq (k + 1) - u) x) * (dirichletTraceL2L P v x) ∂μ| ≤
        robinBilinearBound P D M0 * ‖uSeq (k + 1) - u‖ * ‖v‖ := by
      refine (abs_integral_robin_kernel_le P D (uSeq k) (uSeq (k + 1) - u) v).trans ?_
      have hbm := robinBilinearBound_mono P D (norm_nonneg _) (hbdd k)
      gcongr
    have hB := abs_integral_phi_expRobinFactor_sub_le hadm (hbdd k) hu hu v
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  have hzero : Tendsto (fun k : ℕ ↦
      robinBilinearBound P D M0 * ‖uSeq (k + 1) - u‖ * ‖v‖ + ξ * ‖uSeq k - u‖ * ‖v‖)
      atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k : ℕ ↦ ‖uSeq k - u‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hlim.sub (tendsto_const_nhds (x := u))).norm
    have hnorm1 : Tendsto (fun k : ℕ ↦ ‖uSeq (k + 1) - u‖) atTop (𝓝 0) :=
      hnorm0.comp (tendsto_add_atTop_nat 1)
    have ht1 : Tendsto (fun k : ℕ ↦ robinBilinearBound P D M0 * ‖uSeq (k + 1) - u‖ * ‖v‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        (hnorm1.const_mul (robinBilinearBound P D M0)).mul_const ‖v‖
    have ht2 : Tendsto (fun k : ℕ ↦ ξ * ‖uSeq k - u‖ * ‖v‖) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hnorm0.const_mul ξ).mul_const ‖v‖
    simpa only [add_zero] using ht1.add ht2
  intro ε hε
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with k hk
  exact lt_of_le_of_lt (hdiff_le k) hk

/-- Section 5: the strong `V`-limit `u` of the approximation sequence `(u_k)` is a weak solution
of the nonlinear exponential Robin problem `(S)`. -/
theorem isWeakSolutionS_of_tendsto_approxSeq {P : BoundaryPartition} {D : RobinBoundaryData P}
    {ξ : ℝ} (hadm : AdmissibleRobinWeight P D ξ) {u : DirichletSpace P}
    (hlim : Tendsto (approxSeq P D (phi_R_nonneg_of_admissible hadm)) atTop (𝓝 u)) :
    IsWeakSolutionS P D u := by
  set hφ := phi_R_nonneg_of_admissible hadm
  set uSeq := approxSeq P D hφ
  have hu : ‖u‖ ≤ constantM0 P D :=
    le_of_tendsto hlim.norm (Eventually.of_forall (approxSeq_norm_le P D hφ))
  rw [isWeakSolutionS_iff_factor]
  intro v
  have hinner : Tendsto (fun k : ℕ ↦ ⟪uSeq (k + 1), v⟫_ℝ) atTop (𝓝 ⟪u, v⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto u).comp
      (hlim.comp (tendsto_add_atTop_nat 1))
  have hrobin := tendsto_robin_pairing hadm hlim (approxSeq_norm_le P D hφ) hu v
  have hlhs := hinner.add hrobin
  have hconst : (fun k : ℕ ↦ ⟪uSeq (k + 1), v⟫_ℝ +
      ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (uSeq k) x) *
        (dirichletTraceL2L P (uSeq (k + 1)) x) * (dirichletTraceL2L P v x)
        ∂(diskSurfaceMeasure.restrict P.Γ_R)) = fun _ ↦ rhsFunctional P D v := by
    ext k
    exact (isWeakSolutionSk_iff P D _ _).mp (approxSeq_isWeakSolutionSk P D hφ k) v
  rw [hconst] at hlhs
  exact tendsto_nhds_unique hlhs tendsto_const_nhds

/-! ### Part 4: Section 6 — Uniqueness, Main Theorem (Theorem 2.1), and Non-Vacuity -/

/-- Section 6: uniqueness of weak solutions to problem `(S)` in the closed ball
`overline{B_V(0, M_0)}` via the contraction estimate `‖v₁ - v₂‖² ≤ ξ ‖v₁ - v₂‖²`. -/
theorem eq_of_isWeakSolutionS_on_closedBall {P : BoundaryPartition} {D : RobinBoundaryData P}
    {ξ : ℝ} (hadm : AdmissibleRobinWeight P D ξ) {v₁ v₂ : DirichletSpace P}
    (hv₁ : ‖v₁‖ ≤ constantM0 P D) (hv₂ : ‖v₂‖ ≤ constantM0 P D)
    (hsol₁ : IsWeakSolutionS P D v₁) (hsol₂ : IsWeakSolutionS P D v₂) : v₁ = v₂ := by
  have ⟨_, hξ1, _⟩ := admissibleRobinWeight_def ▸ hadm
  set w : DirichletSpace P := v₁ - v₂
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  rw [isWeakSolutionS_iff_factor] at hsol₁ hsol₂
  have h1 := hsol₁ w
  have h2 := hsol₂ w
  have hdiff : ⟪w, w⟫_ℝ +
      ((∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₁ x) *
          (dirichletTraceL2L P v₁ x) * (dirichletTraceL2L P w x) ∂μ) -
        (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₂ x) *
          (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ)) = 0 := by
    have hinner : ⟪w, w⟫_ℝ = ⟪v₁, w⟫_ℝ - ⟪v₂, w⟫_ℝ := inner_sub_left v₁ v₂ w
    linarith
  have hsplit :
      (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₁ x) *
          (dirichletTraceL2L P v₁ x) * (dirichletTraceL2L P w x) ∂μ) -
        (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₂ x) *
          (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ) =
      (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₁ x) *
          (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) ∂μ) +
        (∫ x, phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P v₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P v₂ x)) *
          (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ) := by
    have hint1 := integrable_robin_kernel P D v₁ v₁ w
    have hint2 := integrable_robin_kernel P D v₂ v₂ w
    have hint3 := integrable_robin_kernel P D v₁ w w
    have hint4 : Integrable (fun x ↦ phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P v₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P v₂ x)) *
        (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x)) μ :=
      ((integrable_robin_kernel P D v₁ v₂ w).sub hint2).congr
        (ae_of_all _ fun x ↦ by dsimp [Pi.sub_apply]; ring)
    rw [← integral_sub hint1 hint2, ← integral_add hint3 hint4]
    refine integral_congr_ae ?_
    filter_upwards [dirichletTraceL2L_sub_ae P v₁ v₂] with x hx
    have hwx : dirichletTraceL2L P w x = dirichletTraceL2L P v₁ x - dirichletTraceL2L P v₂ x := hx
    rw [hwx]; ring
  have hpos : 0 ≤ ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₁ x) *
      (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    have hφ := phiRVal_nonneg_of_admissible hadm x
    have hf := (expRobinFactor_pos D.hα0 D.hα1 (dirichletTraceL2L P v₁ x)).le
    have hsq : 0 ≤ (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) := mul_self_nonneg _
    rw [mul_assoc (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P v₁ x))]
    exact mul_nonneg (mul_nonneg hφ hf) hsq
  have hsq_le : ‖w‖ ^ 2 ≤ ξ * ‖w‖ ^ 2 := by
    have hnorm_sq : ‖w‖ ^ 2 ≤
        |∫ x, phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P v₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P v₂ x)) *
          (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ| := by
      rw [real_inner_self_eq_norm_sq, hsplit] at hdiff
      linarith [neg_le_abs (∫ x, phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P v₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P v₂ x)) *
        (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ)]
    have hbound : |∫ x, phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P v₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P v₂ x)) *
        (dirichletTraceL2L P v₂ x) * (dirichletTraceL2L P w x) ∂μ| ≤ ξ * ‖w‖ * ‖w‖ :=
      abs_integral_phi_expRobinFactor_sub_le hadm hv₁ hv₂ hv₂ w
    have hle := hnorm_sq.trans hbound
    nlinarith [sq ‖w‖]
  have hw0 : ‖w‖ = 0 := by
    by_contra hne
    have hpos_w : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    nlinarith [sq_pos_of_pos hpos_w]
  exact sub_eq_zero.mp (norm_eq_zero.mp hw0)

/-- Global uniqueness of weak solutions to problem `(S)` in the entire Hilbert space `V`
(for any nonnegative continuous Robin weight `φ ≥ 0`), via strict monotonicity of `expRobinNonlin`.
-/
theorem eq_of_isWeakSolutionS {P : BoundaryPartition} {D : RobinBoundaryData P}
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) {v₁ v₂ : DirichletSpace P}
    (hsol₁ : IsWeakSolutionS P D v₁) (hsol₂ : IsWeakSolutionS P D v₂) : v₁ = v₂ := by
  set w : DirichletSpace P := v₁ - v₂
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  have hint_nonlin : ∀ u : DirichletSpace P,
      Integrable (fun x ↦ phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P u x) *
        (dirichletTraceL2L P w x)) μ := fun u ↦
    (integrable_robin_kernel P D u u w).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [← expRobinFactor_mul_self]; ring)
  rw [isWeakSolutionS_def] at hsol₁ hsol₂
  have h1 := hsol₁ w
  have h2 := hsol₂ w
  have hdiff : ⟪w, w⟫_ℝ +
      ∫ x, phiRVal P D x *
        (expRobinNonlin D.α (dirichletTraceL2L P v₁ x) -
          expRobinNonlin D.α (dirichletTraceL2L P v₂ x)) *
        (dirichletTraceL2L P v₁ x - dirichletTraceL2L P v₂ x) ∂μ = 0 := by
    have hinner : ⟪w, w⟫_ℝ = ⟪v₁, w⟫_ℝ - ⟪v₂, w⟫_ℝ := inner_sub_left v₁ v₂ w
    have hsub_int :
        (∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P v₁ x) *
            (dirichletTraceL2L P w x) ∂μ) -
          (∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P v₂ x) *
            (dirichletTraceL2L P w x) ∂μ) =
          ∫ x, phiRVal P D x *
            (expRobinNonlin D.α (dirichletTraceL2L P v₁ x) -
              expRobinNonlin D.α (dirichletTraceL2L P v₂ x)) *
            (dirichletTraceL2L P v₁ x - dirichletTraceL2L P v₂ x) ∂μ := by
      rw [← integral_sub (hint_nonlin v₁) (hint_nonlin v₂)]
      refine integral_congr_ae ?_
      filter_upwards [dirichletTraceL2L_sub_ae P v₁ v₂] with x hx
      have hwx : dirichletTraceL2L P w x = dirichletTraceL2L P v₁ x - dirichletTraceL2L P v₂ x := hx
      rw [hwx]; ring
    linarith
  have hpos : 0 ≤ ∫ x, phiRVal P D x *
      (expRobinNonlin D.α (dirichletTraceL2L P v₁ x) -
        expRobinNonlin D.α (dirichletTraceL2L P v₂ x)) *
      (dirichletTraceL2L P v₁ x - dirichletTraceL2L P v₂ x) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    rw [mul_assoc]
    exact mul_nonneg (phiRVal_nonneg_of P D hφ x)
      (expRobinNonlin_sub_mul_nonneg D.hα0 D.hα1 _ _)
  rw [real_inner_self_eq_norm_sq] at hdiff
  have hw0 : ‖w‖ = 0 := by nlinarith [sq_nonneg ‖w‖, norm_nonneg w]
  exact sub_eq_zero.mp (norm_eq_zero.mp hw0)

/-- Main Theorem (Theorem 2.1): under `AdmissibleRobinWeight P D ξ`, problem `(S)` admits a
unique weak solution `u ∈ DirichletSpace P` in the closed ball `‖v‖_V ≤ M_0`. -/
theorem exists_unique_isWeakSolutionS_in_closedBall {P : BoundaryPartition}
    {D : RobinBoundaryData P} {ξ : ℝ} (hadm : AdmissibleRobinWeight P D ξ) :
    ∃! u : DirichletSpace P, ‖u‖ ≤ constantM0 P D ∧ IsWeakSolutionS P D u := by
  obtain ⟨u, hlim, hu⟩ := exists_tendsto_approxSeq hadm
  have hsol : IsWeakSolutionS P D u := isWeakSolutionS_of_tendsto_approxSeq hadm hlim
  exact ⟨u, ⟨hu, hsol⟩, fun v ⟨hv, hvsol⟩ ↦
    eq_of_isWeakSolutionS_on_closedBall hadm hv hu hvsol hsol⟩

/-- Main Theorem (Theorem 2.1), expanded form with iterative convergence and uniqueness. -/
theorem exists_isWeakSolutionS_and_unique {P : BoundaryPartition}
    {D : RobinBoundaryData P} {ξ : ℝ} (hadm : AdmissibleRobinWeight P D ξ) :
    ∃ u : DirichletSpace P,
      IsWeakSolutionS P D u ∧
      ‖u‖ ≤ constantM0 P D ∧
      Tendsto (approxSeq P D (phi_R_nonneg_of_admissible hadm)) atTop (𝓝 u) ∧
      ∀ v : DirichletSpace P, ‖v‖ ≤ constantM0 P D → IsWeakSolutionS P D v → v = u := by
  obtain ⟨u, hlim, hu⟩ := exists_tendsto_approxSeq hadm
  have hsol : IsWeakSolutionS P D u := isWeakSolutionS_of_tendsto_approxSeq hadm hlim
  exact ⟨u, hsol, hu, hlim, fun v hv hvsol ↦
    eq_of_isWeakSolutionS_on_closedBall hadm hv hu hvsol hsol⟩

/-- End-to-end non-vacuity of Main Theorem 2.1: on `canonicalBoundaryPartition`, there exist
admissible boundary data `(D, ξ)` with nonzero `φ_N`, `g`, `φ_R` and a strictly nonzero weak
solution `u ≠ 0` of problem `(S)` in the closed ball `‖u‖_V ≤ M_0`. -/
theorem exists_nontrivial_isWeakSolutionS :
    ∃ (P : BoundaryPartition) (D : RobinBoundaryData P) (ξ : ℝ) (u : DirichletSpace P),
      AdmissibleRobinWeight P D ξ ∧ D.φ_R ≠ 0 ∧ D.g ≠ 0 ∧
      ‖u‖ ≤ constantM0 P D ∧ IsWeakSolutionS P D u ∧ u ≠ 0 := by
  let P : BoundaryPartition := canonicalBoundaryPartition
  have hfin_N : IsFiniteMeasure (diskSurfaceMeasure.restrict P.Γ_N) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)⟩
  have hfin_R : IsFiniteMeasure (diskSurfaceMeasure.restrict P.Γ_R) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)⟩
  have h1N : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (diskSurfaceMeasure.restrict P.Γ_N) := memLp_const 1
  have h1R : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (diskSurfaceMeasure.restrict P.Γ_R) := memLp_const 1
  let φN : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_N) := h1N.toLp _
  let gR : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_R) := h1R.toLp _
  have hφN_ne : φN ≠ 0 := by
    intro h0
    have h0ae : (h1N.toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_N] 0 := by
      change (φN : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure.restrict P.Γ_N] 0
      rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_N] 0 := h1N.coeFn_toLp.symm.trans h0ae
    have hzero : diskSurfaceMeasure P.Γ_N = 0 := by
      have hset : {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≠ 0} = Set.univ := by ext; simp
      have hnull := MeasureTheory.ae_iff.mp hae
      change diskSurfaceMeasure.restrict P.Γ_N {x | ¬ (1 : ℝ) = 0} = 0 at hnull
      rwa [hset, Measure.restrict_apply_univ] at hnull
    exact P.pos_N.ne' hzero
  have hgR_ne : gR ≠ 0 := by
    intro h0
    have h0ae : (h1R.toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_R] 0 := by
      change (gR : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure.restrict P.Γ_R] 0
      rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_R] 0 := h1R.coeFn_toLp.symm.trans h0ae
    have hzero : diskSurfaceMeasure P.Γ_R = 0 := by
      have hset : {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≠ 0} = Set.univ := by ext; simp
      have hnull := MeasureTheory.ae_iff.mp hae
      change diskSurfaceMeasure.restrict P.Γ_R {x | ¬ (1 : ℝ) = 0} = 0 at hnull
      rwa [hset, Measure.restrict_apply_univ] at hnull
    exact P.pos_R.ne' hzero
  let D0 : RobinBoundaryData P :=
    ⟨1 / 2, by norm_num, by norm_num, φN, hφN_ne, gR, ContinuousMap.const _ 0⟩
  let c : ℝ := (1 / 4) * constantLambda P D0
  have hc_pos : 0 < c := mul_pos (by norm_num) (constantLambda_pos P D0)
  let D : RobinBoundaryData P :=
    ⟨1 / 2, by norm_num, by norm_num, φN, hφN_ne, gR, ContinuousMap.const _ c⟩
  have hLam_eq : constantLambda P D = constantLambda P D0 := by simp [D, D0]
  have hadm : AdmissibleRobinWeight P D (1 / 2) := by
    rw [admissibleRobinWeight_def]
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_⟩
    change 0 ≤ c ∧ c ≤ (1 / 2) * constantLambda P D
    rw [hLam_eq]
    exact ⟨hc_pos.le, by dsimp [c]; linarith [constantLambda_pos P D0]⟩
  have hφR_ne : D.φ_R ≠ 0 := by
    intro h0
    obtain ⟨xR, hxR⟩ := P.nonempty_R
    have hv : D.φ_R ⟨xR, subset_closure hxR⟩ = 0 := by rw [h0]; rfl
    exact hc_pos.ne' hv
  obtain ⟨u, ⟨hu_norm, hu_sol⟩, _⟩ := exists_unique_isWeakSolutionS_in_closedBall hadm
  refine ⟨P, D, 1 / 2, u, hadm, hφR_ne, hgR_ne, hu_norm, hu_sol, ?_⟩
  intro hu0
  subst hu0
  obtain ⟨x₁, hx₁⟩ := P.nonempty_N
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_N ⟨x₁, P.sub_N hx₁⟩ hx₁
  let bump : ContDiffBump x₁ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  obtain ⟨w, hw_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := unitDisk) (p := 2) isOpen_univ (bump.contDiff (n := 1)).contDiffOn
    (by rw [closure_unitDisk]; exact isCompact_closedBall 0 1) subset_closure (subset_univ _)
  have htr_ae : (diskTraceL w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] bump := by
    rw [diskTraceL_apply]
    exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
      isBoundedLipschitzDomain_unitDisk bump.continuous.continuousOn hw_val
  have hw_mem : w ∈ TauCeti.PDE.scalarMixedDirichletSubmodule zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D := by
    rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff]; refine Lp.ext ?_
    have hpart := TauCeti.PDE.partialBoundaryTraceL_ae_eq zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D w
    rw [← diskTraceL_apply] at hpart
    filter_upwards [hpart, ae_restrict_of_ae htr_ae, ae_restrict_mem P.measurableSet_D,
      Lp.coeFn_zero ℝ 2 (diskSurfaceMeasure.restrict P.Γ_D)] with x h1 h2 hxD h0
    rw [h1, h2, h0]
    exact bump.zero_of_le_dist (by
      simpa [mem_ball] using fun (hxb : x ∈ ball x₁ r) ↦ Set.disjoint_left.mp P.disjoint_DN hxD
        (hr_sub (show dist (⟨x, P.sub_D hxD⟩ : unitCircle) ⟨x₁, P.sub_N hx₁⟩ < r from hxb)))
  let v : DirichletSpace P := ⟨⟨w, hw_mem⟩⟩
  rw [isWeakSolutionS_def] at hu_sol
  have hzv := hu_sol v
  have h0tr : (dirichletTraceL2L P 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 diskSurfaceMeasure
  have hlhs0 : ⟪(0 : DirichletSpace P), v⟫_ℝ +
      ∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P 0 x) *
        (dirichletTraceL2L P v x) ∂(diskSurfaceMeasure.restrict P.Γ_R) = 0 := by
    rw [inner_zero_left, zero_add]
    have hcongr : ∫ x, phiRVal P D x * expRobinNonlin D.α (dirichletTraceL2L P 0 x) *
        (dirichletTraceL2L P v x) ∂(diskSurfaceMeasure.restrict P.Γ_R) =
        ∫ _x, (0 : ℝ) ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae h0tr] with x hx
      rw [hx, Pi.zero_apply, expRobinNonlin_apply, mul_zero, mul_zero, Real.exp_zero, sub_self,
        mul_zero, zero_mul]
    rw [hcongr, integral_zero]
  rw [hlhs0, rhsFunctional_apply] at hzv
  have htr_v : (dirichletTraceL2L P v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure]
      bump := by simpa only [dirichletTraceL2L_apply] using htr_ae
  have hR_zero : ∫ x, D.g x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_R) = 0 := by
    have hcongr : ∫ x, D.g x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_R) =
        ∫ _x, (0 : ℝ) ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae htr_v, ae_restrict_mem P.measurableSet_R] with x hxv hxR
      rw [hxv, bump.zero_of_le_dist (by
        simpa [mem_ball] using fun (hxb : x ∈ ball x₁ r) ↦ Set.disjoint_left.mp P.disjoint_NR
          (hr_sub (show dist (⟨x, P.sub_R hxR⟩ : unitCircle) ⟨x₁, P.sub_N hx₁⟩ < r from hxb)) hxR),
        mul_zero]
    rw [hcongr, integral_zero]
  have hN_pos : 0 < ∫ x, D.φ_N x * dirichletTraceL2L P v x
      ∂(diskSurfaceMeasure.restrict P.Γ_N) := by
    have hcongr : ∫ x, D.φ_N x * dirichletTraceL2L P v x ∂(diskSurfaceMeasure.restrict P.Γ_N) =
        ∫ x, bump x ∂(diskSurfaceMeasure.restrict P.Γ_N) := by
      refine integral_congr_ae ?_
      filter_upwards [h1N.coeFn_toLp, ae_restrict_of_ae htr_v] with x hx1 hxv
      change (h1N.toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) x * _ = _
      rw [hx1, hxv, one_mul]
    rw [hcongr]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := unitCircle ∩ ball x₁ (r / 2)
    have hS_sub : S ⊆ P.Γ_N := fun x ⟨hxC, hxb⟩ ↦
      hr_sub (show dist (⟨x, hxC⟩ : unitCircle) ⟨x₁, P.sub_N hx₁⟩ < r by
        have hlt : dist x x₁ < r / 2 := mem_ball.mp hxb
        change dist x x₁ < r
        linarith)
    have hS_m : MeasurableSet S := isClosed_sphere.measurableSet.inter isOpen_ball.measurableSet
    have hS_pos : 0 < diskSurfaceMeasure S := by
      have hopen : IsOpen ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S) := by
        have hpre : (Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S =
            (Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' ball x₁ (r / 2) := by
          ext ⟨x, _⟩; simp [S]
        rw [hpre]; exact isOpen_ball.preimage continuous_subtype_val
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [diskSurfaceMeasure_eq_map_haarAddCircle, Measure.map_apply measurable_circleParam hS_m,
        smul_apply, smul_eq_mul]
      have hpre_open : IsOpen (circleParam ⁻¹' S) := by
        have hcomp : circleParam ⁻¹' S = TauCeti.circleSphereHomeomorph ⁻¹'
            ((Subtype.val : unitCircle → EuclideanSpace ℝ (Fin 2)) ⁻¹' S) := by
          ext t; simp only [Set.mem_preimage, circleParam_apply]
        rw [hcomp]; exact hopen.preimage TauCeti.circleSphereHomeomorph.continuous
      have hpre_ne : (circleParam ⁻¹' S).Nonempty := by
        refine ⟨TauCeti.circleSphereHomeomorph.symm ⟨x₁, P.sub_N hx₁⟩, ?_⟩
        change circleParam (TauCeti.circleSphereHomeomorph.symm ⟨x₁, P.sub_N hx₁⟩) ∈ S
        rw [circleParam_apply, Homeomorph.apply_symm_apply]
        exact ⟨P.sub_N hx₁, mem_ball_self (half_pos hr_pos)⟩
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
        (hpre_open.measure_pos _ hpre_ne).ne'
    have hS_fin : diskSurfaceMeasure S ≠ ⊤ :=
      ((measure_mono (Set.subset_univ _)).trans_lt (by
        rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)).ne
    have hbump_int : Integrable bump (diskSurfaceMeasure.restrict P.Γ_N) :=
      Integrable.of_bound bump.continuous.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg bump.nonneg]; exact bump.le_one)
    calc
      0 < (diskSurfaceMeasure S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_fin
      _ = ∫ _x in S, (1 : ℝ) ∂(diskSurfaceMeasure.restrict P.Γ_N) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
              Measure.restrict_apply hS_m, Set.inter_eq_left.mpr hS_sub]
      _ ≤ ∫ x in S, bump x ∂(diskSurfaceMeasure.restrict P.Γ_N) := by
            refine setIntegral_mono_on (integrableOn_const (by
              rw [Measure.restrict_apply hS_m, Set.inter_eq_left.mpr hS_sub]; exact hS_fin))
              hbump_int.integrableOn hS_m fun x hx ↦ ?_
            rw [bump.one_of_mem_closedBall (ball_subset_closedBall hx.2)]
      _ ≤ ∫ x, bump x ∂(diskSurfaceMeasure.restrict P.Γ_N) :=
            setIntegral_le_integral hbump_int (ae_of_all _ fun _ ↦ bump.nonneg)
  linarith

end Papers.arxiv_2603_00339

end
