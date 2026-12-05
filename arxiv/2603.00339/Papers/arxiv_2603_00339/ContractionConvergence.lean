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

public import Papers.arxiv_2603_00339.ApproximationSystem

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Contraction Estimate and Strong Convergence (Section 4)

This module formalizes Section 4 (Lemma 4.1 and Remark 4.1) of *Laplace problem with an
exponential nonlinear boundary condition* by Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda
(`arXiv:2603.00339`), under standard Lean axioms.

## Main Definitions and Results

- `dirichletTraceL2L_sub_ae`: almost-everywhere linearity of `dirichletTraceL2L` on `Γ_R`.
- `lintegral_abs_expRobinFactor_sub_mul_mul_le` and `abs_integral_phi_expRobinFactor_sub_le`:
  the three-term Taylor–Hölder contraction estimate (`J_1 + J_2 + J_3`) bounded by
  `constantLambdaDenom P D * ‖u₁ - u₂‖ * ‖w‖`.
- `approxDiff`, `approxDiff_contraction_succ`, `exists_contraction_const`: Lemma 4.1 (`lem4.1`),
  establishing `‖w_k‖_V ≤ K ‖w_{k-1}‖_V` with `K = ξ ∈ (0, 1)`.
- `cauchySeq_approxSeq`, `exists_tendsto_approxSeq`: Remark 4.1, strong convergence of `(u_k)`
  in the Hilbert space `V = DirichletSpace P` to a limit `u` with `‖u‖_V ≤ M_0`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2603_00339

/-! ### Part 1: Shared Taylor–Hölder Contraction Bound (`J_1 + J_2 + J_3`) -/

/-- Almost-everywhere subtraction rule for the boundary trace `dirichletTraceL2L` on `Γ_R`. -/
lemma dirichletTraceL2L_sub_ae (P : BoundaryPartition) (u₁ u₂ : DirichletSpace P) :
    ∀ᵐ x ∂(diskSurfaceMeasure.restrict P.Γ_R),
      (dirichletTraceL2L P (u₁ - u₂) : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        (dirichletTraceL2L P u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          (dirichletTraceL2L P u₂ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  have hsub := Lp.coeFn_sub (dirichletTraceL2L P u₁) (dirichletTraceL2L P u₂)
  rw [← map_sub] at hsub
  filter_upwards [ae_restrict_of_ae hsub] with x hx
  simpa only [Pi.sub_apply] using hx

/-- Core three-term Taylor–Hölder estimate (`J_1 + J_2 + J_3` in Lemma 4.1):
for any `u₁, u₂, v ∈ V` with `‖u₁‖, ‖u₂‖, ‖v‖ ≤ M_0` and any `w ∈ V`,
`∫⁻_{Γ_R} ‖(f_α(u₁) - f_α(u₂)) v w‖ₑ dσ ≤ (β_3³ M_0 + β_4⁴ M_0² + (C M_0)³ R(C M_0)) ‖u₁ - u₂‖ ‖w‖`.
-/
theorem lintegral_abs_expRobinFactor_sub_mul_mul_le (P : BoundaryPartition)
    (D : RobinBoundaryData P) {u₁ u₂ v : DirichletSpace P}
    (hu₁ : ‖u₁‖ ≤ constantM0 P D) (hu₂ : ‖u₂‖ ≤ constantM0 P D) (hv : ‖v‖ ≤ constantM0 P D)
    (w : DirichletSpace P) :
    ∫⁻ x, ‖(expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
        (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ
      ∂(diskSurfaceMeasure.restrict P.Γ_R) ≤
      ENNReal.ofReal (constantLambdaDenom P D * ‖u₁ - u₂‖ * ‖w‖) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set M0 := constantM0 P D
  set t₁ : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P u₁)
  set t₂ : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P u₂)
  set td : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P (u₁ - u₂))
  set tv : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P v)
  set tw : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P w)
  have hM0_pos : 0 < M0 := constantM0_pos P D
  have hC_pos : 0 < constantC P := constantC_pos P
  have ht₁ : AEStronglyMeasurable t₁ μ := (Lp.aestronglyMeasurable _).restrict
  have ht₂ : AEStronglyMeasurable t₂ μ := (Lp.aestronglyMeasurable _).restrict
  have htd : AEStronglyMeasurable td μ := (Lp.aestronglyMeasurable _).restrict
  have htv : AEStronglyMeasurable tv μ := (Lp.aestronglyMeasurable _).restrict
  have htw : AEStronglyMeasurable tw μ := (Lp.aestronglyMeasurable _).restrict
  let F1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal |taylorCoeff D.α 2| * (‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ)
  let F2 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal |taylorCoeff D.α 3| *
      (‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ + ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ)
  let F3m : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun m x ↦
    ENNReal.ofReal (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
      (‖t₁ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ +
        ‖t₂ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ)
  have hF1_m : AEMeasurable F1 μ :=
    aemeasurable_const.mul ((htd.eNorm.mul htv.eNorm).mul htw.eNorm)
  have hF2_m : AEMeasurable F2 μ :=
    aemeasurable_const.mul
      ((((ht₁.eNorm.mul htd.eNorm).mul htv.eNorm).mul htw.eNorm).add
        (((ht₂.eNorm.mul htd.eNorm).mul htv.eNorm).mul htw.eNorm))
  have hF3m_m : ∀ m : ℕ, AEMeasurable (F3m m) μ := fun m ↦
    aemeasurable_const.mul
      (((((ht₁.eNorm.pow_const (m + 2)).mul htv.eNorm).mul htd.eNorm).mul htw.eNorm).add
        ((((ht₂.eNorm.pow_const (m + 2)).mul htv.eNorm).mul htd.eNorm).mul htw.eNorm))
  have hF3_m : AEMeasurable (fun x ↦ ∑' m : ℕ, F3m m x) μ := AEMeasurable.tsum hF3m_m
  have hae_le : ∀ᵐ x ∂μ,
      ‖(expRobinFactor D.α (t₁ x) - expRobinFactor D.α (t₂ x)) * tv x * tw x‖ₑ ≤
        F1 x + F2 x + ∑' m : ℕ, F3m m x := by
    filter_upwards [dirichletTraceL2L_sub_ae P u₁ u₂] with x hdx
    have hdx' : td x = t₁ x - t₂ x := hdx
    have hsub := abs_expRobinFactor_sub_le D.α (t₁ x) (t₂ x)
    have hdom := summable_expRobinFactor_sub_tail D.α (t₁ x) (t₂ x)
    have htail_nn : ∀ m : ℕ, 0 ≤ |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |t₁ x - t₂ x| * |tv x| * |tw x| := fun m ↦ by
      positivity
    have htail_sum : Summable (fun m : ℕ ↦ |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |t₁ x - t₂ x| * |tv x| * |tw x|) :=
      (hdom.mul_right |tv x|).mul_right |tw x|
    have habs_mul : |(expRobinFactor D.α (t₁ x) - expRobinFactor D.α (t₂ x)) * tv x * tw x| ≤
        |taylorCoeff D.α 2| * (|td x| * |tv x| * |tw x|) +
        |taylorCoeff D.α 3| *
          (|t₁ x| * |td x| * |tv x| * |tw x| + |t₂ x| * |td x| * |tv x| * |tw x|) +
        ∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
          (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x| := by
      rw [abs_mul, abs_mul]
      calc
        |expRobinFactor D.α (t₁ x) - expRobinFactor D.α (t₂ x)| * |tv x| * |tw x|
            ≤ (|taylorCoeff D.α 2| * |t₁ x - t₂ x| +
                |taylorCoeff D.α 3| * (|t₁ x| + |t₂ x|) * |t₁ x - t₂ x| +
                ∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
                  (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |t₁ x - t₂ x|) * |tv x| * |tw x| := by
              gcongr
        _ = |taylorCoeff D.α 2| * (|t₁ x - t₂ x| * |tv x| * |tw x|) +
            |taylorCoeff D.α 3| *
              (|t₁ x| * |t₁ x - t₂ x| * |tv x| * |tw x| +
                |t₂ x| * |t₁ x - t₂ x| * |tv x| * |tw x|) +
            ((∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
              (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |t₁ x - t₂ x|) * |tv x|) * |tw x| := by ring
        _ = |taylorCoeff D.α 2| * (|td x| * |tv x| * |tw x|) +
            |taylorCoeff D.α 3| *
              (|t₁ x| * |td x| * |tv x| * |tw x| + |t₂ x| * |td x| * |tv x| * |tw x|) +
            ∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
              (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x| := by
            rw [← tsum_mul_right, ← tsum_mul_right, ← hdx']
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal habs_mul).trans ?_
    have htsum_nn : 0 ≤ ∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x| :=
      tsum_nonneg fun m ↦ by positivity
    rw [ENNReal.ofReal_add (by positivity) htsum_nn,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    have h1_eq : ENNReal.ofReal (|taylorCoeff D.α 2| * (|td x| * |tv x| * |tw x|)) = F1 x := by
      dsimp [F1]; simp only [Real.eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (abs_nonneg _)]
    have h2_eq : ENNReal.ofReal (|taylorCoeff D.α 3| *
        (|t₁ x| * |td x| * |tv x| * |tw x| + |t₂ x| * |td x| * |tv x| * |tw x|)) = F2 x := by
      dsimp [F2]; simp only [Real.eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; congr 1
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (abs_nonneg _)]
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (abs_nonneg _)]
    have h3_eq : ENNReal.ofReal (∑' m : ℕ, |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
        (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x|) =
        ∑' m : ℕ, F3m m x := by
      have htail_sum' : Summable (fun m : ℕ ↦ |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
          (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x|) := by
        simpa only [← hdx'] using htail_sum
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) htail_sum']
      congr 1; ext m; dsimp [F3m]
      have hrew : |taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ) *
          (|t₁ x| ^ (m + 2) + |t₂ x| ^ (m + 2)) * |td x| * |tv x| * |tw x| =
          (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
            (|t₁ x| ^ (m + 2) * |tv x| * |td x| * |tw x| +
              |t₂ x| ^ (m + 2) * |tv x| * |td x| * |tw x|) := by ring
      rw [hrew, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; simp only [Real.eNorm_eq_ofReal_abs]; congr 1
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
    rw [h1_eq, h2_eq, h3_eq]
  have hJ1 : ∫⁻ x, F1 x ∂μ ≤
      ENNReal.ofReal (betaConst P 3 ^ 3 * M0 * ‖u₁ - u₂‖ * ‖w‖) := by
    dsimp [F1]
    have hF1_prod : AEMeasurable (fun x ↦ ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ) μ :=
      (htd.eNorm.mul htv.eNorm).mul htw.eNorm
    rw [lintegral_const_mul'' _ hF1_prod]
    have hβ3 : 0 ≤ betaConst P 3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
    have h3 := lintegral_enorm_mul_three_le htd htv htw
    have hd3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3)
      (u₁ - u₂)
    have hv3 :=
      (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3) v).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hβ3))
    have hw3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3) w
    have hb2 : ENNReal.ofReal |taylorCoeff D.α 2| ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal (abs_taylorCoeff_two_le D.hα0 D.hα1)
    calc
      ENNReal.ofReal |taylorCoeff D.α 2| * ∫⁻ x, ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ ∂μ
          ≤ ENNReal.ofReal 1 *
              (ENNReal.ofReal (betaConst P 3 * ‖u₁ - u₂‖) *
                ENNReal.ofReal (betaConst P 3 * M0) *
                ENNReal.ofReal (betaConst P 3 * ‖w‖)) := by
            gcongr
            exact h3.trans (mul_le_mul' (mul_le_mul' hd3 hv3) hw3)
      _ = ENNReal.ofReal (betaConst P 3 ^ 3 * M0 * ‖u₁ - u₂‖ * ‖w‖) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hJ2 : ∫⁻ x, F2 x ∂μ ≤
      ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖) := by
    dsimp [F2]
    have ha1 : AEMeasurable (fun x ↦ ‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ) μ :=
      ((ht₁.eNorm.mul htd.eNorm).mul htv.eNorm).mul htw.eNorm
    have ha2 : AEMeasurable (fun x ↦ ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ) μ :=
      ((ht₂.eNorm.mul htd.eNorm).mul htv.eNorm).mul htw.eNorm
    have hlin2 :
        ∫⁻ x, ENNReal.ofReal |taylorCoeff D.α 3| *
            (‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ + ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ) ∂μ =
          ENNReal.ofReal |taylorCoeff D.α 3| *
            ((∫⁻ x, ‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ ∂μ) +
              (∫⁻ x, ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ ∂μ)) := by
      have hsum_m : AEMeasurable (fun x ↦
          ‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ + ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ) μ :=
        ha1.add ha2
      rw [lintegral_const_mul'' _ hsum_m, lintegral_add_left' ha1]
    rw [hlin2]
    have hβ4 : 0 ≤ betaConst P 4 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 4)).le
    have h4_1 := lintegral_enorm_mul_four_le ht₁ htd htv htw
    have h4_2 := lintegral_enorm_mul_four_le ht₂ htd htv htw
    have h1_4 :=
      (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 4) u₁).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu₁ hβ4))
    have h2_4 :=
      (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 4) u₂).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu₂ hβ4))
    have hv_4 :=
      (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 4) v).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hβ4))
    have hd_4 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 4)
      (u₁ - u₂)
    have hw_4 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 4) w
    have hterm_b : ENNReal.ofReal (betaConst P 4 * M0) *
        ENNReal.ofReal (betaConst P 4 * ‖u₁ - u₂‖) *
        ENNReal.ofReal (betaConst P 4 * M0) *
        ENNReal.ofReal (betaConst P 4 * ‖w‖) =
        ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hb3 := two_mul_abs_taylorCoeff_three_le D.hα0 D.hα1
    calc
      ENNReal.ofReal |taylorCoeff D.α 3| *
          ((∫⁻ x, ‖t₁ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ ∂μ) +
            (∫⁻ x, ‖t₂ x‖ₑ * ‖td x‖ₑ * ‖tv x‖ₑ * ‖tw x‖ₑ ∂μ))
          ≤ ENNReal.ofReal |taylorCoeff D.α 3| *
              (ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖) +
                ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖)) := by
            gcongr
            · exact h4_1.trans
                ((mul_le_mul' (mul_le_mul' (mul_le_mul' h1_4 hd_4) hv_4) hw_4).trans_eq hterm_b)
            · exact h4_2.trans
                ((mul_le_mul' (mul_le_mul' (mul_le_mul' h2_4 hd_4) hv_4) hw_4).trans_eq hterm_b)
      _ = ENNReal.ofReal ((2 * |taylorCoeff D.α 3|) *
            (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (abs_nonneg _)]
            congr 1; ring
      _ ≤ ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [show 0 ≤ betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖ by positivity]
  have hJ3 : ∫⁻ x, ∑' m : ℕ, F3m m x ∂μ ≤
      ENNReal.ofReal ((constantC P * M0) ^ 3 * entireRReal (constantC P * M0) *
        ‖u₁ - u₂‖ * ‖w‖) := by
    have htsum_eq : ∫⁻ x, ∑' m : ℕ, F3m m x ∂μ = ∑' m : ℕ, ∫⁻ x, F3m m x ∂μ :=
      lintegral_tsum hF3m_m
    rw [htsum_eq]
    have hJ3m : ∀ m : ℕ, ∫⁻ x, F3m m x ∂μ ≤
        ENNReal.ofReal (((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
          (qCoeff (m + 3) * (constantC P * M0) ^ m)) := fun m ↦ by
      dsimp [F3m]
      let k : ℕ := m + 3
      have hk2 : 2 ≤ k := by omega
      have hk_sub : k - 1 = m + 2 := by omega
      have hp_eq : (k + 2 : ℝ) = ((m + 5 : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
      have hp2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hβk : 0 ≤ betaConst P (k + 2 : ℝ) := (betaConst_pos P hp2).le
      have ha1 : AEMeasurable (fun x ↦ ‖t₁ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ) μ :=
        (((ht₁.eNorm.pow_const (m + 2)).mul htv.eNorm).mul htd.eNorm).mul htw.eNorm
      have ha2 : AEMeasurable (fun x ↦ ‖t₂ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ) μ :=
        (((ht₂.eNorm.pow_const (m + 2)).mul htv.eNorm).mul htd.eNorm).mul htw.eNorm
      have hsum_m : AEMeasurable (fun x ↦
          ‖t₁ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ +
            ‖t₂ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ) μ := ha1.add ha2
      rw [lintegral_const_mul'' _ hsum_m, lintegral_add_left' ha1]
      have h4_1 := lintegral_enorm_pow_mul_four_le ht₁ htv htd htw hk2
      have h4_2 := lintegral_enorm_pow_mul_four_le ht₂ htv htd htw hk2
      rw [hk_sub] at h4_1 h4_2
      have hu1_k := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 u₁).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu₁ hβk))
      have hu2_k := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 u₂).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu₂ hβk))
      have hv_k := (eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 v).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hβk))
      have hd_k := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 (u₁ - u₂)
      have hw_k := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hp2 w
      have hprod_eq : (ENNReal.ofReal (betaConst P (k + 2 : ℝ) * M0)) ^ (m + 2) *
          ENNReal.ofReal (betaConst P (k + 2 : ℝ) * M0) *
          ENNReal.ofReal (betaConst P (k + 2 : ℝ) * ‖u₁ - u₂‖) *
          ENNReal.ofReal (betaConst P (k + 2 : ℝ) * ‖w‖) =
          ENNReal.ofReal (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k * ‖u₁ - u₂‖ * ‖w‖) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [k]; rw [mul_pow]; ring
      have hb_le : |taylorCoeff D.α (m + 4)| ≤ 2 / ((m + 4).factorial : ℝ) :=
        abs_taylorCoeff_le D.hα0 D.hα1 (m + 4)
      have hβ_pow := betaConst_pow_add_two_le P hk2
      have hreal :
          2 * (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
              (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k * ‖u₁ - u₂‖ * ‖w‖) ≤
            ((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
              (qCoeff (m + 3) * (constantC P * M0) ^ m) := by
        have hk_le_rpow :
            ((k : ℝ) * (k + 2 : ℝ) ^ ((k : ℝ) / 2)) ≤ (k + 2 : ℝ) ^ (((k + 2 : ℝ) / 2)) := by
          have hk2_pos : (0 : ℝ) < (k + 2 : ℝ) := by dsimp [k]; positivity
          calc
            (k : ℝ) * (k + 2 : ℝ) ^ ((k : ℝ) / 2)
                ≤ (k + 2 : ℝ) * (k + 2 : ℝ) ^ ((k : ℝ) / 2) := by
                  gcongr; linarith
            _ = (k + 2 : ℝ) ^ (1 : ℝ) * (k + 2 : ℝ) ^ ((k : ℝ) / 2) := by rw [Real.rpow_one]
            _ = (k + 2 : ℝ) ^ (1 + (k : ℝ) / 2) := (Real.rpow_add hk2_pos _ _).symm
            _ = (k + 2 : ℝ) ^ (((k + 2 : ℝ) / 2)) := by congr 1; ring
        have hq_eq : qCoeff (m + 3) =
            4 / ((m + 4).factorial : ℝ) * (k + 2 : ℝ) ^ (((k + 2 : ℝ) / 2)) := by
          rw [qCoeff_apply]
        have hCM_pow : constantC P ^ k * M0 ^ k =
            (constantC P * M0) ^ 3 * (constantC P * M0) ^ m := by
          rw [← mul_pow]; dsimp [k]; rw [pow_add]; ring
        have hk_cast : ((m + 3 : ℕ) : ℝ) = (k : ℝ) := rfl
        rw [hk_cast, hq_eq]
        calc
          2 * (|taylorCoeff D.α (m + 4)| * (k : ℝ)) *
              (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k * ‖u₁ - u₂‖ * ‖w‖)
              ≤ 2 * ((2 / ((m + 4).factorial : ℝ)) * (k : ℝ)) *
                  (((k + 2 : ℝ) ^ ((k : ℝ) / 2) * constantC P ^ k) * M0 ^ k *
                    ‖u₁ - u₂‖ * ‖w‖) := by
                gcongr
          _ = (4 / ((m + 4).factorial : ℝ)) * ((k : ℝ) * (k + 2 : ℝ) ^ ((k : ℝ) / 2)) *
                (constantC P ^ k * M0 ^ k) * ‖u₁ - u₂‖ * ‖w‖ := by ring
          _ ≤ (4 / ((m + 4).factorial : ℝ)) * ((k + 2 : ℝ) ^ (((k + 2 : ℝ) / 2))) *
                (constantC P ^ k * M0 ^ k) * ‖u₁ - u₂‖ * ‖w‖ := by gcongr
          _ = ((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
                (4 / ((m + 4).factorial : ℝ) * (k + 2 : ℝ) ^ (((k + 2 : ℝ) / 2)) *
                  (constantC P * M0) ^ m) := by rw [hCM_pow]; ring
      calc
        ENNReal.ofReal (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
            ((∫⁻ x, ‖t₁ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ ∂μ) +
              (∫⁻ x, ‖t₂ x‖ₑ ^ (m + 2) * ‖tv x‖ₑ * ‖td x‖ₑ * ‖tw x‖ₑ ∂μ))
            ≤ ENNReal.ofReal (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
                (ENNReal.ofReal (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k * ‖u₁ - u₂‖ * ‖w‖) +
                  ENNReal.ofReal (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k *
                    ‖u₁ - u₂‖ * ‖w‖)) := by
              gcongr
              · exact h4_1.trans
                  ((mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hu1_k _) hv_k) hd_k)
                    hw_k).trans_eq hprod_eq)
              · exact h4_2.trans
                  ((mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hu2_k _) hv_k) hd_k)
                    hw_k).trans_eq hprod_eq)
        _ = ENNReal.ofReal (2 * (|taylorCoeff D.α (m + 4)| * ((m + 3 : ℕ) : ℝ)) *
              (betaConst P (k + 2 : ℝ) ^ (k + 2) * M0 ^ k * ‖u₁ - u₂‖ * ‖w‖)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
              (qCoeff (m + 3) * (constantC P * M0) ^ m)) := ENNReal.ofReal_le_ofReal hreal
    refine (tsum_le_tsum hJ3m).trans ?_
    have hsumm : Summable (fun m : ℕ ↦ ((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
        (qCoeff (m + 3) * (constantC P * M0) ^ m)) :=
      (summable_qCoeff_mul_pow (constantC P * M0)).mul_left _
    have hnn : ∀ m : ℕ, 0 ≤ ((constantC P * M0) ^ 3 * ‖u₁ - u₂‖ * ‖w‖) *
        (qCoeff (m + 3) * (constantC P * M0) ^ m) := fun m ↦ by
      have hq := (qCoeff_pos (m + 3)).le; positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm, tsum_mul_left, ← entireRReal_apply]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hsum_all :
      ∫⁻ x, F1 x + F2 x + ∑' m : ℕ, F3m m x ∂μ =
        ∫⁻ x, F1 x ∂μ + ∫⁻ x, F2 x ∂μ + ∫⁻ x, ∑' m : ℕ, F3m m x ∂μ := by
    have hF12_m : AEMeasurable (fun x ↦ F1 x + F2 x) μ := hF1_m.add hF2_m
    rw [lintegral_add_left' hF12_m, lintegral_add_left' hF1_m]
  calc
    ∫⁻ x, ‖(expRobinFactor D.α (t₁ x) - expRobinFactor D.α (t₂ x)) * tv x * tw x‖ₑ ∂μ
        ≤ ∫⁻ x, F1 x + F2 x + ∑' m : ℕ, F3m m x ∂μ := lintegral_mono_ae hae_le
    _ = ∫⁻ x, F1 x ∂μ + ∫⁻ x, F2 x ∂μ + ∫⁻ x, ∑' m : ℕ, F3m m x ∂μ := hsum_all
    _ ≤ ENNReal.ofReal (betaConst P 3 ^ 3 * M0 * ‖u₁ - u₂‖ * ‖w‖) +
          ENNReal.ofReal (betaConst P 4 ^ 4 * M0 ^ 2 * ‖u₁ - u₂‖ * ‖w‖) +
          ENNReal.ofReal ((constantC P * M0) ^ 3 * entireRReal (constantC P * M0) *
            ‖u₁ - u₂‖ * ‖w‖) := add_le_add (add_le_add hJ1 hJ2) hJ3
    _ = ENNReal.ofReal (constantLambdaDenom P D * ‖u₁ - u₂‖ * ‖w‖) := by
          have hβ3 : 0 ≤ betaConst P 3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
          have hβ4 : 0 ≤ betaConst P 4 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 4)).le
          have hR : 0 ≤ entireRReal (constantC P * M0) := (entireRReal_pos (by positivity)).le
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; rw [constantLambdaDenom_apply]; ring

/-- Contraction boundary-integral estimate: under `AdmissibleRobinWeight P D ξ`, for any
`u₁, u₂, v ∈ V` with `‖u₁‖, ‖u₂‖, ‖v‖ ≤ M_0` and any `w ∈ V`,
`|∫_{Γ_R} φ(x) (f_α(u₁) - f_α(u₂)) v w dσ| ≤ ξ ‖u₁ - u₂‖_V ‖w‖_V`. -/
theorem abs_integral_phi_expRobinFactor_sub_le {P : BoundaryPartition} {D : RobinBoundaryData P}
    {ξ : ℝ} (hadm : AdmissibleRobinWeight P D ξ) {u₁ u₂ v : DirichletSpace P}
    (hu₁ : ‖u₁‖ ≤ constantM0 P D) (hu₂ : ‖u₂‖ ≤ constantM0 P D) (hv : ‖v‖ ≤ constantM0 P D)
    (w : DirichletSpace P) :
    |∫ x, phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
        (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)
      ∂(diskSurfaceMeasure.restrict P.Γ_R)| ≤ ξ * ‖u₁ - u₂‖ * ‖w‖ := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  have ⟨hξ0, _, _⟩ := admissibleRobinWeight_def ▸ hadm
  have hint : Integrable (fun x ↦ phiRVal P D x *
      (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
        expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
      (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)) μ := by
    refine ((integrable_robin_kernel P D u₁ v w).sub (integrable_robin_kernel P D u₂ v w)).congr
      (ae_of_all _ fun x ↦ by dsimp [Pi.sub_apply]; ring)
  have h1 : |∫ x, phiRVal P D x *
      (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
        expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
      (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x) ∂μ| ≤
      (∫⁻ x, ‖phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
        (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ∂μ).toReal := by
    have ha : |∫ x, phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
        (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x) ∂μ| ≤
        ∫ x, ‖phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
          (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ ∂μ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    refine ha.trans_eq ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have hlint_le :
      ∫⁻ x, ‖phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
        (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ∂μ ≤
        ENNReal.ofReal (ξ * ‖u₁ - u₂‖ * ‖w‖) := by
    have hpt : ∀ x,
        ‖phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
          (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ≤
          ENNReal.ofReal (ξ * constantLambda P D) *
            ‖(expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
              expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
              (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ := fun x ↦ by
      have hφ : |phiRVal P D x| ≤ ξ * constantLambda P D :=
        (abs_phiRVal_le_norm P D x).trans (norm_phi_R_le_of_admissible hadm)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul (mul_nonneg hξ0.le (constantLambda_pos P D).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrew : phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
          (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x) =
          phiRVal P D x *
            ((expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
              expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
              (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)) := by ring
      rw [hrew, abs_mul]
      exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
    have hcore := lintegral_abs_expRobinFactor_sub_mul_mul_le P D hu₁ hu₂ hv w
    have hm : AEStronglyMeasurable
        (fun x ↦ (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
          expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
          (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)) μ :=
      ((((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).restrict).sub
        ((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _).restrict)).mul
        (Lp.aestronglyMeasurable _).restrict).mul (Lp.aestronglyMeasurable _).restrict
    calc
      ∫⁻ x, ‖phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
            expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
          (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (ξ * constantLambda P D) *
              ‖(expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
                expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
                (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ∂μ :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (ξ * constantLambda P D) *
            ∫⁻ x, ‖(expRobinFactor D.α (dirichletTraceL2L P u₁ x) -
              expRobinFactor D.α (dirichletTraceL2L P u₂ x)) *
              (dirichletTraceL2L P v x) * (dirichletTraceL2L P w x)‖ₑ ∂μ :=
            lintegral_const_mul'' _ hm.eNorm
      _ ≤ ENNReal.ofReal (ξ * constantLambda P D) *
            ENNReal.ofReal (constantLambdaDenom P D * ‖u₁ - u₂‖ * ‖w‖) := by gcongr
      _ = ENNReal.ofReal (ξ * ‖u₁ - u₂‖ * ‖w‖) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hξ0.le (constantLambda_pos P D).le)]
            congr 1
            have hcancel := constantLambda_mul_denom P D
            calc
              ξ * constantLambda P D * (constantLambdaDenom P D * ‖u₁ - u₂‖ * ‖w‖)
                  = ξ * (constantLambda P D * constantLambdaDenom P D) * ‖u₁ - u₂‖ * ‖w‖ := by ring
              _ = ξ * ‖u₁ - u₂‖ * ‖w‖ := by rw [hcancel, mul_one]
  exact h1.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity)))

/-! ### Part 2: Section 4 — Contraction Estimate (Lemma 4.1) and Strong Convergence -/

/-- Successive difference `w_k = u_{k+1} - u_k` of the approximation sequence (Section 4). -/
def approxDiff (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) (k : ℕ) : DirichletSpace P :=
  approxSeq P D hφ (k + 1) - approxSeq P D hφ k

/-- Evaluation formula for `approxDiff`. -/
@[simp]
theorem approxDiff_apply (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) (k : ℕ) :
    approxDiff P D hφ k = approxSeq P D hφ (k + 1) - approxSeq P D hφ k := by rfl

/-- Lemma 4.1 (`lem4.1`): contraction estimate `‖w_{k+1}‖_V ≤ ξ ‖w_k‖_V` for all `k ∈ ℕ`
under `AdmissibleRobinWeight P D ξ`. -/
theorem approxDiff_contraction_succ {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) (k : ℕ) :
    ‖approxDiff P D (phi_R_nonneg_of_admissible hadm) (k + 1)‖ ≤
      ξ * ‖approxDiff P D (phi_R_nonneg_of_admissible hadm) k‖ := by
  have ⟨hξ0, _, _⟩ := admissibleRobinWeight_def ▸ hadm
  set hφ := phi_R_nonneg_of_admissible hadm
  set u := approxSeq P D hφ
  set w := approxDiff P D hφ (k + 1)
  set wPrev := approxDiff P D hφ k
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  have hsol_next := (isWeakSolutionSk_iff P D _ _).mp (approxSeq_isWeakSolutionSk P D hφ (k + 1)) w
  have hsol_curr := (isWeakSolutionSk_iff P D _ _).mp (approxSeq_isWeakSolutionSk P D hφ k) w
  have hdiff : ⟪w, w⟫_ℝ +
      (∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) *
          (dirichletTraceL2L P (u (k + 2)) x) * (dirichletTraceL2L P w x) ∂μ -
        ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u k) x) *
          (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x) ∂μ) = 0 := by
    have hinner : ⟪w, w⟫_ℝ = ⟪u (k + 2), w⟫_ℝ - ⟪u (k + 1), w⟫_ℝ := by
      dsimp [w, approxDiff]; exact inner_sub_left _ _ _
    linarith
  have hsplit :
      ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) *
          (dirichletTraceL2L P (u (k + 2)) x) * (dirichletTraceL2L P w x) ∂μ -
        ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u k) x) *
          (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x) ∂μ =
      ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) *
          (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) ∂μ +
        ∫ x, phiRVal P D x *
          (expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) -
            expRobinFactor D.α (dirichletTraceL2L P (u k) x)) *
          (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x) ∂μ := by
    have hint1 := integrable_robin_kernel P D (u (k + 1)) (u (k + 2)) w
    have hint2 := integrable_robin_kernel P D (u k) (u (k + 1)) w
    have hint3 := integrable_robin_kernel P D (u (k + 1)) w w
    have hint4 : Integrable (fun x ↦ phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P (u k) x)) *
        (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x)) μ :=
      ((integrable_robin_kernel P D (u (k + 1)) (u (k + 1)) w).sub hint2).congr
        (ae_of_all _ fun x ↦ by dsimp [Pi.sub_apply]; ring)
    rw [← integral_sub hint1 hint2, ← integral_add hint3 hint4]
    refine integral_congr_ae ?_
    filter_upwards [dirichletTraceL2L_sub_ae P (u (k + 2)) (u (k + 1))] with x hx
    have hwx : dirichletTraceL2L P w x =
        dirichletTraceL2L P (u (k + 2)) x - dirichletTraceL2L P (u (k + 1)) x := hx
    rw [hwx]; ring
  have hpos_term : 0 ≤ ∫ x, phiRVal P D x *
      expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) *
      (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    have h1 := phiRVal_nonneg_of_admissible hadm x
    have h2 := (expRobinFactor_pos D.hα0 D.hα1 (dirichletTraceL2L P (u (k + 1)) x)).le
    have h3 : 0 ≤ (dirichletTraceL2L P w x) * (dirichletTraceL2L P w x) := mul_self_nonneg _
    rw [mul_assoc (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x))]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hnorm_sq : ‖w‖ ^ 2 ≤
      |∫ x, phiRVal P D x *
        (expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) -
          expRobinFactor D.α (dirichletTraceL2L P (u k) x)) *
        (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x) ∂μ| := by
    rw [real_inner_self_eq_norm_sq, hsplit] at hdiff
    linarith [neg_le_abs (∫ x, phiRVal P D x *
      (expRobinFactor D.α (dirichletTraceL2L P (u (k + 1)) x) -
        expRobinFactor D.α (dirichletTraceL2L P (u k) x)) *
      (dirichletTraceL2L P (u (k + 1)) x) * (dirichletTraceL2L P w x) ∂μ)]
  have hbound := abs_integral_phi_expRobinFactor_sub_le hadm
    (approxSeq_norm_le P D hφ (k + 1)) (approxSeq_norm_le P D hφ k)
    (approxSeq_norm_le P D hφ (k + 1)) w
  have hsq_le : ‖w‖ ^ 2 ≤ ξ * ‖wPrev‖ * ‖w‖ := hnorm_sq.trans hbound
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact mul_nonneg hξ0.le (norm_nonneg wPrev)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    nlinarith

/-- Lemma 4.1 (`lem4.1`), existential form: there exists `K ∈ (0, 1)` such that
`‖w_k‖_V ≤ K ‖w_{k-1}‖_V` for every `k ≥ 1`. -/
theorem exists_contraction_const {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) :
    ∃ K : ℝ, 0 < K ∧ K < 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖approxDiff P D (phi_R_nonneg_of_admissible hadm) k‖ ≤
          K * ‖approxDiff P D (phi_R_nonneg_of_admissible hadm) (k - 1)‖ := by
  have ⟨hξ0, hξ1, _⟩ := admissibleRobinWeight_def ▸ hadm
  refine ⟨ξ, hξ0, hξ1, fun k hk ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
  simpa using approxDiff_contraction_succ hadm j

/-- Remark 4.1: the iterative sequence `(u_k)_{k ∈ ℕ}` is Cauchy in `DirichletSpace P`. -/
theorem cauchySeq_approxSeq {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) :
    CauchySeq (approxSeq P D (phi_R_nonneg_of_admissible hadm)) := by
  have ⟨hξ0, hξ1, _⟩ := admissibleRobinWeight_def ▸ hadm
  set hφ := phi_R_nonneg_of_admissible hadm
  refine cauchySeq_of_le_geometric ξ ‖approxSeq P D hφ 1‖ hξ1 fun n ↦ ?_
  have hind : ∀ m : ℕ, ‖approxDiff P D hφ m‖ ≤ ‖approxSeq P D hφ 1‖ * ξ ^ m := by
    intro m; induction m with
    | zero => simp [approxDiff]
    | succ m ih =>
      calc
        ‖approxDiff P D hφ (m + 1)‖ ≤ ξ * ‖approxDiff P D hφ m‖ :=
          approxDiff_contraction_succ hadm m
        _ ≤ ξ * (‖approxSeq P D hφ 1‖ * ξ ^ m) := mul_le_mul_of_nonneg_left ih hξ0.le
        _ = ‖approxSeq P D hφ 1‖ * ξ ^ (m + 1) := by rw [pow_succ]; ring
  rw [dist_eq_norm, norm_sub_rev]
  exact hind n

/-- Remark 4.1: the iterative sequence `(u_k)_{k ∈ ℕ}` converges strongly in `DirichletSpace P`
to a limit `u` satisfying `‖u‖_V ≤ M_0`. -/
theorem exists_tendsto_approxSeq {P : BoundaryPartition} {D : RobinBoundaryData P} {ξ : ℝ}
    (hadm : AdmissibleRobinWeight P D ξ) :
    ∃ u : DirichletSpace P,
      Tendsto (approxSeq P D (phi_R_nonneg_of_admissible hadm)) atTop (𝓝 u) ∧
        ‖u‖ ≤ constantM0 P D := by
  set hφ := phi_R_nonneg_of_admissible hadm
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (cauchySeq_approxSeq hadm)
  refine ⟨u, hu, ?_⟩
  exact le_of_tendsto hu.norm (Eventually.of_forall (approxSeq_norm_le P D hφ))

end Papers.arxiv_2603_00339
