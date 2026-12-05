module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems",
   arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import Papers.arxiv_2605_06391.UOTGaussian
public import PaperLib.Optimization.Control.CovarianceSteering.BuresConvexity

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# Finite-Dimensional Separation and Global Optimality for Unbalanced Optimal Transport

This module formalizes the finite-dimensional reduction, convex subproblem structure, closed-form
mass optimization, and global optimality theorem for Gaussian unbalanced optimal transport (UOT)
of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima, *Unbalanced Optimal Transport and
Density Control for Discrete-Time Linear Systems* (`arXiv:2605.06391`, Section 4.2).

## Main declarations

* `Papers.arxiv_2605_06391.uotMeanCost`,
  `Papers.arxiv_2605_06391.uotCovCost`,
  `Papers.arxiv_2605_06391.uotMassPenalty`,
  `Papers.arxiv_2605_06391.uotFiniteDimObjective`,
  `Papers.arxiv_2605_06391.uotSubproblemObjective`.
* `Papers.arxiv_2605_06391.toReal_uotObjective_uotAffineCoupling_eq`,
  `Papers.arxiv_2605_06391.uotObjective_uotAffineCoupling_eq`,
  `Papers.arxiv_2605_06391.uotCovCost_eq_gaussianWassersteinSq_add_klCovReg`.
* `Papers.arxiv_2605_06391.strictConvexOn_uotSubproblemObjective`,
  `Papers.arxiv_2605_06391.exists_isMinOn_uotSubproblemObjective`,
  `Papers.arxiv_2605_06391.unique_isMinOn_uotSubproblemObjective`.
* `Papers.arxiv_2605_06391.uotOptimalMass`,
  `Papers.arxiv_2605_06391.uotOptimalMass_pos`,
  `Papers.arxiv_2605_06391.uotMassObjective_sub_optimal_eq`,
  `Papers.arxiv_2605_06391.isMinOn_uotMassObjective`,
  `Papers.arxiv_2605_06391.uotObjective_uotAlgorithmSolution_le`,
  `Papers.arxiv_2605_06391.isLeast_uotObjective_memFiniteMomentPlus`.

## Source correspondence

* Section 4.2 in `arXiv:2605.06391`: `uotMeanCost`, `uotCovCost`, `uotMassPenalty`,
  `uotFiniteDimObjective`, `toReal_uotObjective_uotAffineCoupling_eq`,
  `uotObjective_uotAffineCoupling_eq`.
* Section 4.2 in `arXiv:2605.06391`: `uotSubproblemObjective`,
  `uotCovCost_eq_gaussianWassersteinSq_add_klCovReg`, `strictConvexOn_uotSubproblemObjective`,
  `exists_isMinOn_uotSubproblemObjective`, `unique_isMinOn_uotSubproblemObjective`.
* Section 4.2, Algorithm 1 and
  Theorem 4 in `arXiv:2605.06391`: `uotOptimalMass`,
  `uotOptimalMass_pos`, `uotMassObjective_sub_optimal_eq`, `isMinOn_uotMassObjective`,
  `uotObjective_uotAlgorithmSolution_le`, `isLeast_uotObjective_memFiniteMomentPlus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix Ring Set PaperLib
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Finite-dimensional UOT objective components and evaluation on affine Gaussian plans -/

section FiniteDimObjective

variable {d : ℕ}

/-- Mean-dependent quadratic cost $M(m_1, m_2)$ in the finite-dimensional Gaussian UOT
formulation. -/
noncomputable def uotMeanCost (γ : ℝ) (mα mβ : EuclideanSpace ℝ (Fin d))
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖m₂ - m₁‖ ^ 2 +
    (γ / 2) * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
    (γ / 2) * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫

theorem uotMeanCost_def (γ : ℝ) (mα mβ : EuclideanSpace ℝ (Fin d))
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    uotMeanCost γ mα mβ Sα Sβ m₁ m₂ =
      ‖m₂ - m₁‖ ^ 2 +
        (γ / 2) * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
        (γ / 2) * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫ := (rfl)

/-- Covariance-dependent cost $C(\Sigma_1, \Sigma_2)$ in the finite-dimensional Gaussian UOT
formulation. -/
noncomputable def uotCovCost (γ : ℝ) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace +
    (γ / 2) * (Sβ⁻¹ * S₂).trace - (γ / 2) * Real.log S₂.det + S₂.trace +
    (γ / 2) * (Sα⁻¹ * S₁).trace - (γ / 2) * Real.log S₁.det + S₁.trace

theorem uotCovCost_def (γ : ℝ) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotCovCost γ Sα Sβ S₁ S₂ =
      -2 * (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)).trace +
        (γ / 2) * (Sβ⁻¹ * S₂).trace - (γ / 2) * Real.log S₂.det + S₂.trace +
        (γ / 2) * (Sα⁻¹ * S₁).trace - (γ / 2) * Real.log S₁.det + S₁.trace := (rfl)

/-- Scalar total-mass penalty $\psi(c)$ in the finite-dimensional Gaussian UOT formulation. -/
noncomputable def uotMassPenalty (d : ℕ) (γ cα cβ : ℝ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : ℝ :=
  (c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
    γ * massScalarDiv c cα + γ * massScalarDiv c cβ

theorem uotMassPenalty_def (d : ℕ) (γ cα cβ : ℝ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    uotMassPenalty d γ cα cβ Sα Sβ c =
      (c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
        γ * massScalarDiv c cα + γ * massScalarDiv c cβ := (rfl)

/-- Reduced finite-dimensional objective $c\,M(m_1, m_2) + c\,C(\Sigma_1, \Sigma_2) + \psi(c)$
for Gaussian UOT. -/
noncomputable def uotFiniteDimObjective (γ cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  c * uotMeanCost γ mα mβ Sα Sβ m₁ m₂ +
    c * uotCovCost γ Sα Sβ S₁ S₂ +
    uotMassPenalty d γ cα cβ Sα Sβ c

theorem uotFiniteDimObjective_def (γ cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotFiniteDimObjective γ cα cβ mα mβ Sα Sβ c m₁ S₁ m₂ S₂ =
      c * uotMeanCost γ mα mβ Sα Sβ m₁ m₂ +
        c * uotCovCost γ Sα Sβ S₁ S₂ +
        uotMassPenalty d γ cα cβ Sα Sβ c := (rfl)

/-- Convex mean-covariance subproblem objective $M(m_1, m_2) + C(\Sigma_1, \Sigma_2)$. -/
noncomputable def uotSubproblemObjective (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  uotMeanCost γ mα mβ Sα Sβ m₁ m₂ + uotCovCost γ Sα Sβ S₁ S₂

theorem uotSubproblemObjective_def (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ =
      uotMeanCost γ mα mβ Sα Sβ m₁ m₂ + uotCovCost γ Sα Sβ S₁ S₂ := (rfl)

theorem uotFiniteDimObjective_eq_mul_subproblem_add (γ cα cβ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotFiniteDimObjective γ cα cβ mα mβ Sα Sβ c m₁ S₁ m₂ S₂ =
      c * uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ +
        uotMassPenalty d γ cα cβ Sα Sβ c := by
  rw [uotFiniteDimObjective_def, uotSubproblemObjective_def]
  ring

private lemma inner_toEuclideanLin_sub_comm (W : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪y - x, W.toEuclideanLin (y - x)⟫ = ⟪x - y, W.toEuclideanLin (x - y)⟫ := by
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  rw [hsub, map_neg, inner_neg_neg]

/-- Exact real-valued evaluation of `uotObjective` at the affine Gaussian coupling
`uotAffineCoupling c m₁ m₂ S₁ S₂` for positive masses and positive-definite covariances. -/
theorem toReal_uotObjective_uotAffineCoupling_eq {γ c cα cβ : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
      (uotAffineCoupling c m₁ m₂ S₁ S₂)).toReal =
      uotFiniteDimObjective γ cα cβ mα mβ Sα Sβ c m₁ S₁ m₂ S₂ := by
  let π := uotAffineCoupling c m₁ m₂ S₁ S₂
  let α := scaledGaussian cα mα Sα
  let β := scaledGaussian cβ mβ Sβ
  have hcpl : IsScaledCoupling π (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) :=
    isScaledCoupling_uotAffineCoupling c m₁ m₂ hS₁ hS₂.posSemidef
  have hcost_eq : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) =
      ENNReal.ofReal (c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) :=
    lintegral_norm_sub_sq_uotAffineCoupling hc.le m₁ m₂ hS₁ hS₂.posSemidef
  have hkl₁_ne : klDiv π.fst α ≠ ∞ := by
    rw [hcpl.fst_eq]; exact klDiv_scaledGaussian_ne_top hc hcα m₁ mα hS₁ hSα
  have hkl₂_ne : klDiv π.snd β ≠ ∞ := by
    rw [hcpl.snd_eq]; exact klDiv_scaledGaussian_ne_top hc hcβ m₂ mβ hS₂ hSβ
  have ht1 : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) ≠ ∞ := by
    rw [hcost_eq]; exact ENNReal.ofReal_ne_top
  have ht2 : ENNReal.ofReal γ * klDiv π.fst α ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl₁_ne
  have ht3 : ENNReal.ofReal γ * klDiv π.snd β ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl₂_ne
  have hgw_nn : 0 ≤ c * TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ :=
    mul_nonneg hc.le (TauCeti.gaussianWassersteinSq_nonneg hS₁ hS₂.posSemidef m₁ m₂)
  rw [uotObjective_def, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩) ht3,
    ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hγ.le, hcost_eq, ENNReal.toReal_ofReal hgw_nn,
    hcpl.fst_eq, hcpl.snd_eq,
    toReal_klDiv_scaledGaussian hc hcα m₁ mα hS₁ hSα,
    toReal_klDiv_scaledGaussian hc hcβ m₂ mβ hS₂ hSβ,
    TauCeti.gaussianWassersteinSq_def, uotFiniteDimObjective_def,
    uotMeanCost_def, uotCovCost_def, uotMassPenalty_def,
    Fintype.card_fin, norm_sub_rev m₁ m₂,
    Real.log_div hSα.det_pos.ne' hS₁.det_pos.ne',
    Real.log_div hSβ.det_pos.ne' hS₂.det_pos.ne',
    inner_toEuclideanLin_sub_comm Sα⁻¹ m₁ mα,
    inner_toEuclideanLin_sub_comm Sβ⁻¹ m₂ mβ]
  ring

/-- Extended-nonnegative evaluation of `uotObjective` at `uotAffineCoupling c m₁ m₂ S₁ S₂`
for positive masses and positive-definite covariances. -/
theorem uotObjective_uotAffineCoupling_eq {γ c cα cβ : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
        (uotAffineCoupling c m₁ m₂ S₁ S₂) =
      ENNReal.ofReal (uotFiniteDimObjective γ cα cβ mα mβ Sα Sβ c m₁ S₁ m₂ S₂) := by
  let π := uotAffineCoupling c m₁ m₂ S₁ S₂
  let α := scaledGaussian cα mα Sα
  let β := scaledGaussian cβ mβ Sβ
  have hcpl : IsScaledCoupling π (scaledGaussian c m₁ S₁) (scaledGaussian c m₂ S₂) :=
    isScaledCoupling_uotAffineCoupling c m₁ m₂ hS₁ hS₂.posSemidef
  have ht1 : (∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π) ≠ ∞ := by
    rw [lintegral_norm_sub_sq_uotAffineCoupling hc.le m₁ m₂ hS₁ hS₂.posSemidef]
    exact ENNReal.ofReal_ne_top
  have ht2 : ENNReal.ofReal γ * klDiv π.fst α ≠ ∞ := by
    rw [hcpl.fst_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_scaledGaussian_ne_top hc hcα m₁ mα hS₁ hSα)
  have ht3 : ENNReal.ofReal γ * klDiv π.snd β ≠ ∞ := by
    rw [hcpl.snd_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (klDiv_scaledGaussian_ne_top hc hcβ m₂ mβ hS₂ hSβ)
  have hne : uotObjective γ α β π ≠ ∞ := by
    rw [uotObjective_def]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ht1, ht2⟩, ht3⟩
  rw [← toReal_uotObjective_uotAffineCoupling_eq hγ hc hcα hcβ mα mβ hSα hSβ m₁ m₂ hS₁ hS₂,
    ENNReal.ofReal_toReal hne]

/-- Decomposition of `uotCovCost` into centered `TauCeti.gaussianWassersteinSq` and
`Matrix.klCovReg` regularizers. -/
theorem uotCovCost_eq_gaussianWassersteinSq_add_klCovReg (γ : ℝ)
    (Sα Sβ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotCovCost γ Sα Sβ S₁ S₂ =
      TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ +
        (γ / 2) * Matrix.klCovReg Sα⁻¹ S₁ +
        (γ / 2) * Matrix.klCovReg Sβ⁻¹ S₂ := by
  rw [uotCovCost_def, TauCeti.gaussianWassersteinSq_def, Matrix.klCovReg_def, Matrix.klCovReg_def]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  ring

/-- Decomposition of `uotSubproblemObjective` into `TauCeti.gaussianWassersteinSq`, mean
quadratic regularizers, and `Matrix.klCovReg` covariance regularizers. -/
theorem uotSubproblemObjective_eq_gaussianWassersteinSq_add (γ : ℝ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) (Sα Sβ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ : EuclideanSpace ℝ (Fin d)) (S₁ : Matrix (Fin d) (Fin d) ℝ)
    (m₂ : EuclideanSpace ℝ (Fin d)) (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ =
      TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ +
        (γ / 2) * ⟪m₁ - mα, Sα⁻¹.toEuclideanLin (m₁ - mα)⟫ +
        (γ / 2) * ⟪m₂ - mβ, Sβ⁻¹.toEuclideanLin (m₂ - mβ)⟫ +
        (γ / 2) * Matrix.klCovReg Sα⁻¹ S₁ +
        (γ / 2) * Matrix.klCovReg Sβ⁻¹ S₂ := by
  rw [uotSubproblemObjective_def, uotMeanCost_def, uotCovCost_def,
    TauCeti.gaussianWassersteinSq_def, Matrix.klCovReg_def, Matrix.klCovReg_def,
    norm_sub_rev m₁ m₂]
  ring

end FiniteDimObjective

/-! ### 2. Strict convexity and existence of a global minimizer for the subproblem -/

section SubproblemConvexity

variable {d : ℕ}

private lemma posDef_sqrt_inv_properties {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let C := CFC.sqrt S
    C.det ≠ 0 ∧ S⁻¹ = C⁻¹ * C⁻¹ ∧ (C⁻¹)ᵀ = C⁻¹ := by
  intro C
  have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hCt : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC_psd.isHermitian.eq
  have hCC : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hC_det : C.det ≠ 0 := fun h0 ↦ by
    have hp := hS.det_pos
    rw [← hCC, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
  have hSinv : S⁻¹ = C⁻¹ * C⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc S * (C⁻¹ * C⁻¹) = C * (C * C⁻¹) * C⁻¹ := by simp only [← hCC, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv C hCu, Matrix.mul_one, Matrix.mul_nonsing_inv C hCu]
  have hCinv_t : (C⁻¹)ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hCt]
  exact ⟨hC_det, hSinv, hCinv_t⟩

private lemma posDef_inv {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.PosDef := by
  obtain ⟨hC_det, hSinv, hCinv_t⟩ := posDef_sqrt_inv_properties hS
  let C := CFC.sqrt S
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
  have hCinv_inj : Function.Injective C⁻¹.vecMul := by
    intro x y hxy
    dsimp only at hxy
    calc x = x ᵥ* (C⁻¹ * C) := by rw [Matrix.nonsing_inv_mul C hCu, vecMul_one]
      _ = (x ᵥ* C⁻¹) ᵥ* C := by rw [vecMul_vecMul]
      _ = (y ᵥ* C⁻¹) ᵥ* C := by rw [hxy]
      _ = y ᵥ* (C⁻¹ * C) := by rw [← vecMul_vecMul]
      _ = y := by rw [Matrix.nonsing_inv_mul C hCu, vecMul_one]
  have hCinv_h : (C⁻¹)ᴴ = C⁻¹ := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : (C⁻¹ * 1 * (C⁻¹)ᴴ).PosDef :=
    Matrix.PosDef.one.mul_mul_conjTranspose_same hCinv_inj
  rwa [Matrix.mul_one, hCinv_h, ← hSinv] at h1

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_toLp_sq_eq_dotProduct (v : Fin d → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).trans (sq (v i))

private lemma inner_inv_toEuclideanLin_eq_norm_sq {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, S⁻¹.toEuclideanLin x⟫ = ‖(CFC.sqrt S)⁻¹.toEuclideanLin x‖ ^ 2 := by
  obtain ⟨_, hSinv, hCinv_t⟩ := posDef_sqrt_inv_properties hS
  let C := CFC.sqrt S
  have hvec : (CFC.sqrt S)⁻¹.toEuclideanLin x = WithLp.toLp 2 (C⁻¹ *ᵥ x.ofLp) := rfl
  calc ⟪x, S⁻¹.toEuclideanLin x⟫
      = x.ofLp ⬝ᵥ ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) *ᵥ x.ofLp := by
        rw [inner_toEuclideanLin_eq_dotProduct, hSinv]
    _ = x.ofLp ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp)) := by
        rw [Matrix.mulVec_mulVec]
    _ = (x.ofLp ᵥ* (CFC.sqrt S)⁻¹) ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) :=
        Matrix.dotProduct_mulVec _ _ _
    _ = ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) ⬝ᵥ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) := by
        rw [← Matrix.mulVec_transpose, hCinv_t]
    _ = ‖(CFC.sqrt S)⁻¹.toEuclideanLin x‖ ^ 2 := by
        rw [hvec, norm_toLp_sq_eq_dotProduct]

private lemma inner_inv_toEuclideanLin_nonneg {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  rw [inner_inv_toEuclideanLin_eq_norm_sq hS]
  exact sq_nonneg _

private lemma inner_inv_toEuclideanLin_pos {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  rw [inner_inv_toEuclideanLin_eq_norm_sq hS]
  refine sq_pos_of_ne_zero fun h0 ↦ hx ?_
  obtain ⟨hC_det, _, _⟩ := posDef_sqrt_inv_properties hS
  have hCu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr hC_det
  have hvec0 : (CFC.sqrt S)⁻¹ *ᵥ x.ofLp = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp h0)
  have hx0 : x.ofLp = 0 := by
    calc x.ofLp = ((CFC.sqrt S) * (CFC.sqrt S)⁻¹) *ᵥ x.ofLp := by
          rw [Matrix.mul_nonsing_inv _ hCu, Matrix.one_mulVec]
      _ = (CFC.sqrt S) *ᵥ ((CFC.sqrt S)⁻¹ *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hvec0, Matrix.mulVec_zero]
  exact WithLp.ofLp_injective 2 hx0

private lemma exists_coercive_inner_inv_toEuclideanLin {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      c₀ * ‖x‖ ^ 2 ≤ ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  obtain ⟨hC_det, _, _⟩ := posDef_sqrt_inv_properties hS
  let C := CFC.sqrt S
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_det
  let K : ℝ := (∑ i : Fin d, ∑ j : Fin d, C i j ^ 2) + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, C i j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [K]; linarith
  refine ⟨1 / K, by positivity, fun x ↦ ?_⟩
  let v : Fin d → ℝ := C⁻¹ *ᵥ x.ofLp
  have hCv : C *ᵥ v = x.ofLp := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCu, Matrix.one_mulVec]
  have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, (∑ j : Fin d, C i j * v j) ^ 2 := by
    have hx_eq : x = WithLp.toLp 2 (C *ᵥ v) := by rw [hCv]
    rw [hx_eq, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  have hv_sq : ⟪x, S⁻¹.toEuclideanLin x⟫ = ∑ j : Fin d, v j ^ 2 := by
    rw [inner_inv_toEuclideanLin_eq_norm_sq hS]
    change ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have hcs : ∑ i : Fin d, (∑ j : Fin d, C i j * v j) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, C i j ^ 2) * ∑ j : Fin d, v j ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ C i j) (fun j ↦ v j)
  have hbound : ‖x‖ ^ 2 ≤ K * ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    rw [hx_sq, hv_sq]
    have hv_nn : 0 ≤ ∑ j : Fin d, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hv_nn)
  rw [one_div, inv_mul_le_iff₀ hK_pos]
  exact hbound

private lemma quad_convex_combination_sub {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHermitian)
    (m₀ x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪x - m₀, W.toEuclideanLin (x - m₀)⟫ + b * ⟪y - m₀, W.toEuclideanLin (y - m₀)⟫ -
      ⟪(a • x + b • y) - m₀, W.toEuclideanLin ((a • x + b • y) - m₀)⟫ =
      a * b * ⟪x - y, W.toEuclideanLin (x - y)⟫ := by
  let u := x - m₀
  let v := y - m₀
  have hcomb : (a • x + b • y) - m₀ = a • u + b • v := by
    calc (a • x + b • y) - m₀ = (a • x + b • y) - (a + b) • m₀ := by rw [hab, one_smul]
      _ = a • (x - m₀) + b • (y - m₀) := by module
  have huv_diff : u - v = x - y := by dsimp [u, v]; abel
  have hsymm : ⟪v, W.toEuclideanLin u⟫ = ⟪u, W.toEuclideanLin v⟫ := by
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW
    exact (real_inner_comm _ _).symm.trans (hs u v)
  rw [hcomb, ← huv_diff]
  change a * ⟪u, W.toEuclideanLin u⟫ + b * ⟪v, W.toEuclideanLin v⟫ -
      ⟪a • u + b • v, W.toEuclideanLin (a • u + b • v)⟫ =
    a * b * ⟪u - v, W.toEuclideanLin (u - v)⟫
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial, hsymm]
  calc a * ⟪u, W.toEuclideanLin u⟫ + b * ⟪v, W.toEuclideanLin v⟫ -
          (a * (a * ⟪u, W.toEuclideanLin u⟫ + b * ⟪u, W.toEuclideanLin v⟫) +
            b * (a * ⟪u, W.toEuclideanLin v⟫ + b * ⟪v, W.toEuclideanLin v⟫))
      = (a + b) * (a * ⟪u, W.toEuclideanLin u⟫ + b * ⟪v, W.toEuclideanLin v⟫) -
          (a * (a * ⟪u, W.toEuclideanLin u⟫ + b * ⟪u, W.toEuclideanLin v⟫) +
            b * (a * ⟪u, W.toEuclideanLin v⟫ + b * ⟪v, W.toEuclideanLin v⟫)) := by rw [hab, one_mul]
    _ = a * b * (⟪u, W.toEuclideanLin u⟫ - ⟪u, W.toEuclideanLin v⟫ -
          (⟪u, W.toEuclideanLin v⟫ - ⟪v, W.toEuclideanLin v⟫)) := by ring

private lemma quad_inv_convex_le {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m₀ x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ⟪(a • x + b • y) - m₀, S⁻¹.toEuclideanLin ((a • x + b • y) - m₀)⟫ ≤
      a * ⟪x - m₀, S⁻¹.toEuclideanLin (x - m₀)⟫ + b * ⟪y - m₀, S⁻¹.toEuclideanLin (y - m₀)⟫ := by
  have hdiff := quad_convex_combination_sub (posDef_inv hS).isHermitian m₀ x y hab
  have hnonneg : 0 ≤ a * b * ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫ :=
    mul_nonneg (mul_nonneg ha.le hb.le) (inner_inv_toEuclideanLin_nonneg hS _)
  linarith

private lemma quad_inv_strictConvex_lt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (m₀ : EuclideanSpace ℝ (Fin d)) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ⟪(a • x + b • y) - m₀, S⁻¹.toEuclideanLin ((a • x + b • y) - m₀)⟫ <
      a * ⟪x - m₀, S⁻¹.toEuclideanLin (x - m₀)⟫ + b * ⟪y - m₀, S⁻¹.toEuclideanLin (y - m₀)⟫ := by
  have hdiff := quad_convex_combination_sub (posDef_inv hS).isHermitian m₀ x y hab
  have hpos : 0 < a * b * ⟪x - y, S⁻¹.toEuclideanLin (x - y)⟫ :=
    mul_pos (mul_pos ha hb) (inner_inv_toEuclideanLin_pos hS (sub_ne_zero.mpr hxy))
  linarith

/-- **Joint strict convexity of `uotSubproblemObjective`** on the positive-definite covariance
product cone `{p | p.2.1.PosDef ∧ p.2.2.2.PosDef}` for `0 < γ` and `Sα, Sβ` positive definite. -/
theorem strictConvexOn_uotSubproblemObjective {γ : ℝ} (hγ : 0 < γ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef) :
    StrictConvexOn ℝ
      {p : EuclideanSpace ℝ (Fin d) ×
        (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) |
        p.2.1.PosDef ∧ p.2.2.2.PosDef}
      (fun p ↦ uotSubproblemObjective γ mα mβ Sα Sβ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine ⟨?_, ?_⟩
  · rw [convex_iff_forall_pos]
    intro p hp q hq a b ha hb _
    exact ⟨(hp.1.smul ha).add (hq.1.smul hb), (hp.2.smul ha).add (hq.2.smul hb)⟩
  · intro p hp q hq hpq a b ha hb hab
    have hγ2 : 0 < γ / 2 := half_pos hγ
    have hgw := MeasureTheory.convexOn_gaussianWassersteinSq.2
      (x := ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) ⟨hp.1.posSemidef, hp.2.posSemidef⟩
      (y := ((q.1, q.2.1), (q.2.2.1, q.2.2.2))) ⟨hq.1.posSemidef, hq.2.posSemidef⟩
      ha.le hb.le hab
    have hq1_le := quad_inv_convex_le hSα mα p.1 q.1 ha hb hab
    have hq2_le := quad_inv_convex_le hSβ mβ p.2.2.1 q.2.2.1 ha hb hab
    have hkl1_le := (Matrix.convexOn_klCovReg_posDef Sα⁻¹).2 hp.1 hq.1 ha.le hb.le hab
    have hkl2_le := (Matrix.convexOn_klCovReg_posDef Sβ⁻¹).2 hp.2 hq.2 ha.le hb.le hab
    simp only [uotSubproblemObjective_eq_gaussianWassersteinSq_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hgw hkl1_le hkl2_le ⊢
    have hcomp : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 ∨ p.2.2.1 ≠ q.2.2.1 ∨ p.2.2.2 ≠ q.2.2.2 := by
      by_contra h
      push Not at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact hpq (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
    rcases hcomp with h1 | h2 | h3 | h4
    · have hq1_lt := quad_inv_strictConvex_lt hSα mα h1 ha hb hab
      nlinarith
    · have hkl1_lt := (Matrix.strictConvexOn_klCovReg_posDef Sα⁻¹).2 hp.1 hq.1 h2 ha hb hab
      simp only [smul_eq_mul] at hkl1_lt
      nlinarith
    · have hq2_lt := quad_inv_strictConvex_lt hSβ mβ h3 ha hb hab
      nlinarith
    · have hkl2_lt := (Matrix.strictConvexOn_klCovReg_posDef Sβ⁻¹).2 hp.2 hq.2 h4 ha hb hab
      simp only [smul_eq_mul] at hkl2_lt
      nlinarith

private lemma continuousOn_cfc_sqrt_of_isCompact_posSemidef
    {K : Set (Matrix (Fin d) (Fin d) ℝ)} (hK : IsCompact K)
    (hpsd : ∀ S ∈ K, S.PosSemidef) :
    ContinuousOn (fun S : Matrix (Fin d) (Fin d) ℝ ↦ CFC.sqrt S) K := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.matrix_trace.continuousOn
  have hspec : ∀ S ∈ K, spectrum ℝ S ⊆ Set.Icc 0 (max R 0) := by
    intro S hS μ hμ
    have hS_psd := hpsd S hS
    rw [hS_psd.1.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i, rfl⟩ := hμ
    refine ⟨hS_psd.eigenvalues_nonneg i, ?_⟩
    have hle_tr : hS_psd.1.eigenvalues i ≤ S.trace := by
      rw [hS_psd.1.trace_eq_sum_eigenvalues]
      exact Finset.single_le_sum (fun j _ ↦ hS_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact hle_tr.trans ((le_abs_self S.trace).trans ((hR S hS).trans (le_max_left R 0)))
  open scoped Matrix.Norms.L2Operator in
  have hcfc := ContinuousOn.cfc'
    (a := fun S : Matrix (Fin d) (Fin d) ℝ ↦ S) (t := K)
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (max R 0)))
    Real.sqrt continuousOn_id hspec
    (hf := Real.continuous_sqrt.continuousOn) (ha' := fun S hS ↦ (hpsd S hS).1)
  refine hcfc.congr fun S hS ↦ ?_
  exact (CFC.sqrt_eq_real_sqrt S (hpsd S hS).nonneg).trans
    (cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero)

/-- **Existence of a global minimizer for `uotSubproblemObjective`**: when `0 < γ` and `Sα, Sβ`
are positive definite, `uotSubproblemObjective` attains its global minimum on
`{p | p.2.1.PosDef ∧ p.2.2.2.PosDef}`. -/
theorem exists_isMinOn_uotSubproblemObjective {γ : ℝ} (hγ : 0 < γ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef) :
    ∃ pStar ∈
      {p : EuclideanSpace ℝ (Fin d) ×
        (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) |
        p.2.1.PosDef ∧ p.2.2.2.PosDef},
      IsMinOn (fun p ↦ uotSubproblemObjective γ mα mβ Sα Sβ p.1 p.2.1 p.2.2.1 p.2.2.2)
        {p | p.2.1.PosDef ∧ p.2.2.2.PosDef} pStar := by
  let D := {p : EuclideanSpace ℝ (Fin d) ×
    (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) |
    p.2.1.PosDef ∧ p.2.2.2.PosDef}
  let f := fun p : EuclideanSpace ℝ (Fin d) ×
    (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
    uotSubproblemObjective γ mα mβ Sα Sβ p.1 p.2.1 p.2.2.1 p.2.2.2
  let p₀ := (mα, Sα, mβ, Sβ)
  have hp₀ : p₀ ∈ D := ⟨hSα, hSβ⟩
  let B₀ : ℝ := f p₀
  have hγ2 : 0 < γ / 2 := half_pos hγ
  have hSα_inv : Sα⁻¹.PosDef := posDef_inv hSα
  have hSβ_inv : Sβ⁻¹.PosDef := posDef_inv hSβ
  obtain ⟨cα, hcα_pos, hcoerc_α⟩ := exists_coercive_inner_inv_toEuclideanLin hSα
  obtain ⟨cβ, hcβ_pos, hcoerc_β⟩ := exists_coercive_inner_inv_toEuclideanLin hSβ
  let Lα : ℝ := (d : ℝ) + Real.log Sα⁻¹.det
  let Lβ : ℝ := (d : ℝ) + Real.log Sβ⁻¹.det
  let B_S₁ : ℝ := (B₀ - (γ / 2) * Lβ) / (γ / 2)
  let B_S₂ : ℝ := (B₀ - (γ / 2) * Lα) / (γ / 2)
  let B_Q : ℝ := (B₀ - (γ / 2) * Lα - (γ / 2) * Lβ) / (γ / 2)
  let R₁ : ℝ := Real.sqrt (max (B_Q / cα) 0)
  let R₂ : ℝ := Real.sqrt (max (B_Q / cβ) 0)
  let K_S₁ := {S : Matrix (Fin d) (Fin d) ℝ | S.PosDef ∧ Matrix.klCovReg Sα⁻¹ S ≤ B_S₁}
  let K_S₂ := {S : Matrix (Fin d) (Fin d) ℝ | S.PosDef ∧ Matrix.klCovReg Sβ⁻¹ S ≤ B_S₂}
  let K_box := Metric.closedBall mα R₁ ×ˢ (K_S₁ ×ˢ (Metric.closedBall mβ R₂ ×ˢ K_S₂))
  have hsub_mem : ∀ p ∈ D, f p ≤ B₀ → p ∈ K_box := by
    intro p hp hle
    have hdecomp := uotSubproblemObjective_eq_gaussianWassersteinSq_add γ mα mβ Sα Sβ
      p.1 p.2.1 p.2.2.1 p.2.2.2
    have hgw_nn : 0 ≤ TauCeti.gaussianWassersteinSq p.1 p.2.2.1 p.2.1 p.2.2.2 :=
      TauCeti.gaussianWassersteinSq_nonneg hp.1 hp.2.posSemidef p.1 p.2.2.1
    have hq1_nn : 0 ≤ ⟪p.1 - mα, Sα⁻¹.toEuclideanLin (p.1 - mα)⟫ :=
      inner_inv_toEuclideanLin_nonneg hSα _
    have hq2_nn : 0 ≤ ⟪p.2.2.1 - mβ, Sβ⁻¹.toEuclideanLin (p.2.2.1 - mβ)⟫ :=
      inner_inv_toEuclideanLin_nonneg hSβ _
    have hkl1_lb : Lα ≤ Matrix.klCovReg Sα⁻¹ p.2.1 := by
      simpa only [Lα, Fintype.card_fin] using Matrix.card_add_log_det_le_klCovReg hSα_inv hp.1
    have hkl2_lb : Lβ ≤ Matrix.klCovReg Sβ⁻¹ p.2.2.2 := by
      simpa only [Lβ, Fintype.card_fin] using Matrix.card_add_log_det_le_klCovReg hSβ_inv hp.2
    have hkl1_ub : Matrix.klCovReg Sα⁻¹ p.2.1 ≤ B_S₁ := by
      rw [le_div_iff₀ hγ2]; dsimp [f] at hle; rw [hdecomp] at hle; nlinarith
    have hkl2_ub : Matrix.klCovReg Sβ⁻¹ p.2.2.2 ≤ B_S₂ := by
      rw [le_div_iff₀ hγ2]; dsimp [f] at hle; rw [hdecomp] at hle; nlinarith
    have hq1_ub : ⟪p.1 - mα, Sα⁻¹.toEuclideanLin (p.1 - mα)⟫ ≤ B_Q := by
      rw [le_div_iff₀ hγ2]; dsimp [f] at hle; rw [hdecomp] at hle; nlinarith
    have hq2_ub : ⟪p.2.2.1 - mβ, Sβ⁻¹.toEuclideanLin (p.2.2.1 - mβ)⟫ ≤ B_Q := by
      rw [le_div_iff₀ hγ2]; dsimp [f] at hle; rw [hdecomp] at hle; nlinarith
    have hm1_ball : p.1 ∈ Metric.closedBall mα R₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖p.1 - mα‖ ^ 2 ≤ max (B_Q / cα) 0 :=
        ((le_div_iff₀' hcα_pos).mpr ((hcoerc_α (p.1 - mα)).trans hq1_ub)).trans
          (le_max_left _ _)
      exact Real.le_sqrt_of_sq_le hsq
    have hm2_ball : p.2.2.1 ∈ Metric.closedBall mβ R₂ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖p.2.2.1 - mβ‖ ^ 2 ≤ max (B_Q / cβ) 0 :=
        ((le_div_iff₀' hcβ_pos).mpr ((hcoerc_β (p.2.2.1 - mβ)).trans hq2_ub)).trans
          (le_max_left _ _)
      exact Real.le_sqrt_of_sq_le hsq
    exact ⟨hm1_ball, ⟨hp.1, hkl1_ub⟩, hm2_ball, ⟨hp.2, hkl2_ub⟩⟩
  have hK_box_compact : IsCompact K_box :=
    (isCompact_closedBall mα R₁).prod
      ((Matrix.isCompact_posDef_klCovReg_le hSα_inv B_S₁).prod
        ((isCompact_closedBall mβ R₂).prod (Matrix.isCompact_posDef_klCovReg_le hSβ_inv B_S₂)))
  have hK_box_sub_D : K_box ⊆ D := fun p hp ↦ ⟨hp.2.1.1, hp.2.2.2.1⟩
  have hsqrt1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      CFC.sqrt p.2.1) K_box :=
    (continuousOn_cfc_sqrt_of_isCompact_posSemidef
      (Matrix.isCompact_posDef_klCovReg_le hSα_inv B_S₁)
      (fun _ hS ↦ hS.1.posSemidef)).comp (continuous_fst.comp continuous_snd).continuousOn
      (fun _ hp ↦ hp.2.1)
  have hmid_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      CFC.sqrt p.2.1 * p.2.2.2 * CFC.sqrt p.2.1) K_box :=
    (hsqrt1.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn).mul hsqrt1
  have hmid_psd : ∀ M ∈ (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      CFC.sqrt p.2.1 * p.2.2.2 * CFC.sqrt p.2.1) '' K_box, M.PosSemidef := by
    rintro _ ⟨p, hp, rfl⟩
    have hC_psd : (CFC.sqrt p.2.1).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg p.2.1)
    have hCt : (CFC.sqrt p.2.1)ᴴ = CFC.sqrt p.2.1 := hC_psd.isHermitian.eq
    simpa only [hCt] using (hp.2.2.2.1.posSemidef).mul_mul_conjTranspose_same (CFC.sqrt p.2.1)
  have hsqrt_mid : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      CFC.sqrt (CFC.sqrt p.2.1 * p.2.2.2 * CFC.sqrt p.2.1)) K_box :=
    (continuousOn_cfc_sqrt_of_isCompact_posSemidef
      (hK_box_compact.image_of_continuousOn hmid_cont) hmid_psd).comp hmid_cont
      (Set.mapsTo_image _ _)
  have hlog1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      Real.log p.2.1.det) K_box := fun p hp ↦
    ((continuous_fst.comp continuous_snd).matrix_det.continuousAt.log
      hp.2.1.1.det_pos.ne').continuousWithinAt
  have hlog2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      Real.log p.2.2.2.det) K_box := fun p hp ↦
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).matrix_det.continuousAt.log
      hp.2.2.2.1.det_pos.ne').continuousWithinAt
  have hf_cont : ContinuousOn f K_box := by
    have heq : f = fun p ↦
        (‖p.2.2.1 - p.1‖ ^ 2 +
          (γ / 2) * (p.1 - mα).ofLp ⬝ᵥ (Sα⁻¹ *ᵥ (p.1 - mα).ofLp) +
          (γ / 2) * (p.2.2.1 - mβ).ofLp ⬝ᵥ (Sβ⁻¹ *ᵥ (p.2.2.1 - mβ).ofLp) +
          (γ / 2) * (Sβ⁻¹ * p.2.2.2).trace + p.2.2.2.trace +
          (γ / 2) * (Sα⁻¹ * p.2.1).trace + p.2.1.trace) -
        2 * (CFC.sqrt (CFC.sqrt p.2.1 * p.2.2.2 * CFC.sqrt p.2.1)).trace -
        (γ / 2) * Real.log p.2.2.2.det - (γ / 2) * Real.log p.2.1.det := by
      funext p
      dsimp [f]
      rw [uotSubproblemObjective_def, uotMeanCost_def, uotCovCost_def,
        inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        WithLp.ofLp_sub, WithLp.ofLp_sub]
      ring
    rw [heq]
    exact ((((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) ×
        (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
        ‖p.2.2.1 - p.1‖ ^ 2 +
          (γ / 2) * (p.1 - mα).ofLp ⬝ᵥ (Sα⁻¹ *ᵥ (p.1 - mα).ofLp) +
          (γ / 2) * (p.2.2.1 - mβ).ofLp ⬝ᵥ (Sβ⁻¹ *ᵥ (p.2.2.1 - mβ).ofLp) +
          (γ / 2) * (Sβ⁻¹ * p.2.2.2).trace + p.2.2.2.trace +
          (γ / 2) * (Sα⁻¹ * p.2.1).trace + p.2.1.trace).continuousOn).sub
      (continuousOn_const.mul (continuous_id.matrix_trace.comp_continuousOn hsqrt_mid))).sub
      (continuousOn_const.mul hlog2)).sub (continuousOn_const.mul hlog1)
  obtain ⟨pStar, hpStar_box, hmin_box⟩ :=
    hK_box_compact.exists_isMinOn ⟨p₀, hsub_mem p₀ hp₀ le_rfl⟩ hf_cont
  refine ⟨pStar, hK_box_sub_D hpStar_box, fun p hp ↦ ?_⟩
  by_cases hp_box : p ∈ K_box
  · exact hmin_box hp_box
  · have hgt : B₀ < f p := lt_of_not_ge fun hle ↦ hp_box (hsub_mem p hp hle)
    exact (hmin_box (hsub_mem p₀ hp₀ le_rfl)).trans hgt.le

/-- Uniqueness of the global minimizer of `uotSubproblemObjective` on
`{p | p.2.1.PosDef ∧ p.2.2.2.PosDef}`. -/
theorem unique_isMinOn_uotSubproblemObjective {γ : ℝ} (hγ : 0 < γ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    {p q : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ))}
    (hp : p.2.1.PosDef ∧ p.2.2.2.PosDef) (hq : q.2.1.PosDef ∧ q.2.2.2.PosDef)
    (hmin_p : IsMinOn (fun r ↦ uotSubproblemObjective γ mα mβ Sα Sβ r.1 r.2.1 r.2.2.1 r.2.2.2)
      {r | r.2.1.PosDef ∧ r.2.2.2.PosDef} p)
    (hmin_q : IsMinOn (fun r ↦ uotSubproblemObjective γ mα mβ Sα Sβ r.1 r.2.1 r.2.2.1 r.2.2.2)
      {r | r.2.1.PosDef ∧ r.2.2.2.PosDef} q) : p = q :=
  (strictConvexOn_uotSubproblemObjective hγ mα mβ hSα hSβ).eq_of_isMinOn hmin_p hmin_q hp hq

end SubproblemConvexity

/-! ### 3. Closed-form optimal mass computation and global optimality of Algorithm 1 -/

section MassOptimizationAndGlobalOptimality

/-- Closed-form optimal total mass $c^\ast = \sqrt{c_\alpha c_\beta}
\exp(-p^\ast / (2\gamma) - L / 4)$ where $L = \log\det\Sigma_\alpha + \log\det\Sigma_\beta - 2d$. -/
noncomputable def uotOptimalMass (d : ℕ) (γ cα cβ : ℝ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) : ℝ :=
  Real.sqrt (cα * cβ) *
    Real.exp (-pStar / (2 * γ) - (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4)

theorem uotOptimalMass_def (d : ℕ) (γ cα cβ : ℝ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    uotOptimalMass d γ cα cβ Sα Sβ pStar =
      Real.sqrt (cα * cβ) *
        Real.exp (-pStar / (2 * γ) - (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) / 4) := (rfl)

/-- Positivity of `uotOptimalMass` whenever `0 < cα` and `0 < cβ`. -/
theorem uotOptimalMass_pos {d : ℕ} {γ cα cβ : ℝ} (hcα : 0 < cα) (hcβ : 0 < cβ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    0 < uotOptimalMass d γ cα cβ Sα Sβ pStar :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos hcα hcβ)) (Real.exp_pos _)

private lemma two_mul_gamma_mul_log_uotOptimalMass {d : ℕ} {γ cα cβ : ℝ}
    (hγ : γ ≠ 0) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    2 * γ * Real.log (uotOptimalMass d γ cα cβ Sα Sβ pStar) =
      γ * Real.log cα + γ * Real.log cβ - pStar -
        (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt (cα * cβ) := Real.sqrt_pos.mpr (mul_pos hcα hcβ)
  rw [uotOptimalMass_def, Real.log_mul hsqrt_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hcα hcβ), Real.log_mul hcα.ne' hcβ.ne']
  field_simp [hγ]
  ring

private lemma uotMassObjective_eq_sub_two_mul_gamma_mul {d : ℕ} {γ cα cβ c : ℝ}
    (hγ : γ ≠ 0) (hcα : 0 < cα) (hcβ : 0 < cβ) (hc : 0 < c)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    c * pStar + uotMassPenalty d γ cα cβ Sα Sβ c =
      2 * γ * (c * Real.log (c / uotOptimalMass d γ cα cβ Sα Sβ pStar) - c) +
        γ * (cα + cβ) := by
  let cStar := uotOptimalMass d γ cα cβ Sα Sβ pStar
  have hcStar : 0 < cStar := uotOptimalMass_pos hcα hcβ Sα Sβ pStar
  have hlog_cStar := two_mul_gamma_mul_log_uotOptimalMass hγ hcα hcβ Sα Sβ pStar
  rw [uotMassPenalty_def, massScalarDiv_def, massScalarDiv_def,
    Real.log_div hc.ne' hcα.ne', Real.log_div hc.ne' hcβ.ne', Real.log_div hc.ne' hcStar.ne']
  calc c * pStar +
          ((c * γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)) +
            γ * (c * (Real.log c - Real.log cα) - c + cα) +
            γ * (c * (Real.log c - Real.log cβ) - c + cβ))
      = -(c * (γ * Real.log cα + γ * Real.log cβ - pStar -
            (γ / 2) * (Real.log Sα.det + Real.log Sβ.det - 2 * (d : ℝ)))) +
          2 * γ * (c * Real.log c - c) + γ * (cα + cβ) := by ring
    _ = -(c * (2 * γ * Real.log cStar)) + 2 * γ * (c * Real.log c - c) + γ * (cα + cβ) := by
          rw [hlog_cStar]
    _ = 2 * γ * (c * (Real.log c - Real.log cStar) - c) + γ * (cα + cβ) := by ring

/-- Exact Bregman-divergence identity for the one-dimensional mass objective
`c ↦ c * pStar + uotMassPenalty d γ cα cβ Sα Sβ c` around `cStar = uotOptimalMass ...`. -/
theorem uotMassObjective_sub_optimal_eq {d : ℕ} {γ cα cβ c : ℝ}
    (hγ : γ ≠ 0) (hcα : 0 < cα) (hcβ : 0 < cβ) (hc : 0 < c)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    (c * pStar + uotMassPenalty d γ cα cβ Sα Sβ c) -
      (uotOptimalMass d γ cα cβ Sα Sβ pStar * pStar +
        uotMassPenalty d γ cα cβ Sα Sβ (uotOptimalMass d γ cα cβ Sα Sβ pStar)) =
      2 * γ * massScalarDiv c (uotOptimalMass d γ cα cβ Sα Sβ pStar) := by
  let cStar := uotOptimalMass d γ cα cβ Sα Sβ pStar
  have hcStar : 0 < cStar := uotOptimalMass_pos hcα hcβ Sα Sβ pStar
  rw [uotMassObjective_eq_sub_two_mul_gamma_mul hγ hcα hcβ hc Sα Sβ pStar,
    uotMassObjective_eq_sub_two_mul_gamma_mul hγ hcα hcβ hcStar Sα Sβ pStar,
    div_self hcStar.ne', Real.log_one, mul_zero, zero_sub, massScalarDiv_def]
  ring

/-- **Global optimality of `uotOptimalMass`** for the one-dimensional separated mass problem on
`(0, ∞)`. -/
theorem isMinOn_uotMassObjective {d : ℕ} {γ cα cβ : ℝ}
    (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (Sα Sβ : Matrix (Fin d) (Fin d) ℝ) (pStar : ℝ) :
    IsMinOn (fun c ↦ c * pStar + uotMassPenalty d γ cα cβ Sα Sβ c)
      (Set.Ioi 0) (uotOptimalMass d γ cα cβ Sα Sβ pStar) := by
  intro c hc
  have hdiff := uotMassObjective_sub_optimal_eq hγ.ne' hcα hcβ hc Sα Sβ pStar
  have hnonneg : 0 ≤ 2 * γ * massScalarDiv c (uotOptimalMass d γ cα cβ Sα Sβ pStar) :=
    mul_nonneg (by positivity) (massScalarDiv_nonneg hc (uotOptimalMass_pos hcα hcβ Sα Sβ pStar))
  exact sub_nonneg.mp (hdiff ▸ hnonneg)

private lemma uotObjective_uotAlgorithmSolution_le_aux {d : ℕ} {γ cα cβ pStar : ℝ}
    (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁Star : EuclideanSpace ℝ (Fin d)) {S₁Star : Matrix (Fin d) (Fin d) ℝ}
    (m₂Star : EuclideanSpace ℝ (Fin d)) {S₂Star : Matrix (Fin d) (Fin d) ℝ}
    (hS₁Star : S₁Star.PosDef) (hS₂Star : S₂Star.PosDef)
    (hpStar : pStar = uotSubproblemObjective γ mα mβ Sα Sβ m₁Star S₁Star m₂Star S₂Star)
    (hmin_sub : IsMinOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      uotSubproblemObjective γ mα mβ Sα Sβ p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | p.2.1.PosDef ∧ p.2.2.2.PosDef} (m₁Star, S₁Star, m₂Star, S₂Star))
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) :
    uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
        (uotAffineCoupling (uotOptimalMass d γ cα cβ Sα Sβ pStar)
          m₁Star m₂Star S₁Star S₂Star) ≤
      uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π := by
  have hcStar_pos : 0 < uotOptimalMass d γ cα cβ Sα Sβ pStar :=
    uotOptimalMass_pos hcα hcβ Sα Sβ pStar
  have hstar_obj : uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
      (uotAffineCoupling (uotOptimalMass d γ cα cβ Sα Sβ pStar)
        m₁Star m₂Star S₁Star S₂Star) =
      ENNReal.ofReal (uotOptimalMass d γ cα cβ Sα Sβ pStar * pStar +
        uotMassPenalty d γ cα cβ Sα Sβ (uotOptimalMass d γ cα cβ Sα Sβ pStar)) := by
    rw [uotObjective_uotAffineCoupling_eq hγ hcStar_pos hcα hcβ mα mβ hSα hSβ
      m₁Star m₂Star hS₁Star hS₂Star, uotFiniteDimObjective_eq_mul_subproblem_add, ← hpStar]
  by_cases htop : uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π = ∞
  · rw [htop]; exact le_top
  · have := hπ.isFiniteMeasure
    rcases (measureMass_nonneg π).eq_or_lt with hmass0 | hmass_pos
    · have hπ0 : π = 0 := by
        by_contra hne
        exact lt_irrefl _ (hmass0 ▸ measureMass_pos_iff.mpr hne)
      have hstar_le_zero : uotOptimalMass d γ cα cβ Sα Sβ pStar * pStar +
          uotMassPenalty d γ cα cβ Sα Sβ (uotOptimalMass d γ cα cβ Sα Sβ pStar) ≤
          γ * (cα + cβ) := by
        rw [uotMassObjective_eq_sub_two_mul_gamma_mul hγ.ne' hcα hcβ hcStar_pos Sα Sβ pStar,
          div_self hcStar_pos.ne', Real.log_one]
        have hpos : 0 < 2 * γ * uotOptimalMass d γ cα cβ Sα Sβ pStar := by positivity
        linarith
      rw [hstar_obj, hπ0, uotObjective_zero hγ.le,
        measureMass_scaledGaussian hcα.le mα Sα, measureMass_scaledGaussian hcβ.le mβ Sβ]
      exact ENNReal.ofReal_le_ofReal hstar_le_zero
    · have hcpl : IsScaledCoupling π π.fst π.snd := isScaledCoupling_iff.mpr ⟨rfl, rfl⟩
      have haff := uotObjective_uotAffineCoupling_le_of_ne_top
        hγ hmass_pos hcα hcβ mα mβ hSα hSβ hπ hcpl rfl htop
      have hS₁ : (TauCeti.covMatrix (normalizeMeasure π.fst)).PosDef := haff.1
      have hS₂ : (TauCeti.covMatrix (normalizeMeasure π.snd)).PosDef := haff.2.1
      have haff_le := haff.2.2.2
      let m₁ := ∫ x, x ∂normalizeMeasure π.fst
      let S₁ := TauCeti.covMatrix (normalizeMeasure π.fst)
      let m₂ := ∫ y, y ∂normalizeMeasure π.snd
      let S₂ := TauCeti.covMatrix (normalizeMeasure π.snd)
      have hmin_app :
          uotSubproblemObjective γ mα mβ Sα Sβ m₁Star S₁Star m₂Star S₂Star ≤
            uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ :=
        hmin_sub (a := (m₁, S₁, m₂, S₂)) ⟨hS₁, hS₂⟩
      have hsub_le : pStar ≤ uotSubproblemObjective γ mα mβ Sα Sβ m₁ S₁ m₂ S₂ :=
        hpStar.trans_le hmin_app
      have hmass_le : uotOptimalMass d γ cα cβ Sα Sβ pStar * pStar +
          uotMassPenalty d γ cα cβ Sα Sβ (uotOptimalMass d γ cα cβ Sα Sβ pStar) ≤
          measureMass π * pStar + uotMassPenalty d γ cα cβ Sα Sβ (measureMass π) :=
        isMinOn_uotMassObjective hγ hcα hcβ Sα Sβ pStar hmass_pos
      have hfin_le : uotOptimalMass d γ cα cβ Sα Sβ pStar * pStar +
          uotMassPenalty d γ cα cβ Sα Sβ (uotOptimalMass d γ cα cβ Sα Sβ pStar) ≤
          uotFiniteDimObjective γ cα cβ mα mβ Sα Sβ (measureMass π) m₁ S₁ m₂ S₂ := by
        rw [uotFiniteDimObjective_eq_mul_subproblem_add]
        exact hmass_le.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsub_le hmass_pos.le) _)
      rw [hstar_obj]
      exact (ENNReal.ofReal_le_ofReal hfin_le).trans
        ((uotObjective_uotAffineCoupling_eq hγ hmass_pos hcα hcβ mα mβ hSα hSβ
          m₁ m₂ hS₁ hS₂).symm.trans_le haff_le)

/-- **Global optimality of Algorithm 1 for Gaussian UOT**: for
`0 < γ, cα, cβ` and positive-definite `Sα, Sβ`, if `(m₁*, S₁*, m₂*, S₂*)` is a global minimizer of
`uotSubproblemObjective` with optimal value `pStar` and `cStar = uotOptimalMass d γ cα cβ Sα Sβ
pStar`, then the affine Gaussian plan `uotAffineCoupling cStar m₁* m₂* S₁* S₂*` minimizes
`uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)` over all
`MemFiniteMomentPlus 2` measures `π`. -/
theorem uotObjective_uotAlgorithmSolution_le {d : ℕ} {γ cα cβ : ℝ}
    (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef)
    (m₁Star : EuclideanSpace ℝ (Fin d)) {S₁Star : Matrix (Fin d) (Fin d) ℝ}
    (m₂Star : EuclideanSpace ℝ (Fin d)) {S₂Star : Matrix (Fin d) (Fin d) ℝ}
    (hS₁Star : S₁Star.PosDef) (hS₂Star : S₂Star.PosDef)
    (hmin_sub : IsMinOn (fun p : EuclideanSpace ℝ (Fin d) ×
      (Matrix (Fin d) (Fin d) ℝ × (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)) ↦
      uotSubproblemObjective γ mα mβ Sα Sβ p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | p.2.1.PosDef ∧ p.2.2.2.PosDef} (m₁Star, S₁Star, m₂Star, S₂Star))
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) :
    let pStar := uotSubproblemObjective γ mα mβ Sα Sβ m₁Star S₁Star m₂Star S₂Star
    let cStar := uotOptimalMass d γ cα cβ Sα Sβ pStar
    uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
        (uotAffineCoupling cStar m₁Star m₂Star S₁Star S₂Star) ≤
      uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) π :=
  uotObjective_uotAlgorithmSolution_le_aux hγ hcα hcβ mα mβ hSα hSβ
    m₁Star m₂Star hS₁Star hS₂Star rfl hmin_sub hπ

/-- Complete global attainment (`IsLeast`) of the Gaussian UOT objective over all
`MemFiniteMomentPlus 2` transport plans. -/
theorem isLeast_uotObjective_memFiniteMomentPlus {d : ℕ} {γ cα cβ : ℝ}
    (hγ : 0 < γ) (hcα : 0 < cα) (hcβ : 0 < cβ)
    (mα mβ : EuclideanSpace ℝ (Fin d)) {Sα Sβ : Matrix (Fin d) (Fin d) ℝ}
    (hSα : Sα.PosDef) (hSβ : Sβ.PosDef) :
    ∃ (cStar : ℝ) (m₁Star m₂Star : EuclideanSpace ℝ (Fin d))
      (S₁Star S₂Star : Matrix (Fin d) (Fin d) ℝ),
      0 < cStar ∧ S₁Star.PosDef ∧ S₂Star.PosDef ∧
      IsLeast
        (uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ) ''
          {π | MemFiniteMomentPlus 2 π})
        (uotObjective γ (scaledGaussian cα mα Sα) (scaledGaussian cβ mβ Sβ)
          (uotAffineCoupling cStar m₁Star m₂Star S₁Star S₂Star)) := by
  obtain ⟨⟨m₁Star, S₁Star, m₂Star, S₂Star⟩, ⟨hS₁Star, hS₂Star⟩, hmin_sub⟩ :=
    exists_isMinOn_uotSubproblemObjective hγ mα mβ hSα hSβ
  let pStar := uotSubproblemObjective γ mα mβ Sα Sβ m₁Star S₁Star m₂Star S₂Star
  let cStar := uotOptimalMass d γ cα cβ Sα Sβ pStar
  refine ⟨cStar, m₁Star, m₂Star, S₁Star, S₂Star,
    uotOptimalMass_pos hcα hcβ Sα Sβ pStar, hS₁Star, hS₂Star, ?_, ?_⟩
  · exact ⟨uotAffineCoupling cStar m₁Star m₂Star S₁Star S₂Star,
      memFiniteMomentPlus_two_uotAffineCoupling cStar m₁Star m₂Star S₁Star S₂Star, rfl⟩
  · rintro _ ⟨π, hπ, rfl⟩
    exact uotObjective_uotAlgorithmSolution_le hγ hcα hcβ mα mβ hSα hSβ
      m₁Star m₂Star hS₁Star hS₂Star hmin_sub hπ

end MassOptimizationAndGlobalOptimality

end Papers.arxiv_2605_06391

end
