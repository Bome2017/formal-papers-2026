module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.PolicyGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Policy-Level Differentiability and Lipschitz Smoothness

This module formalizes the gradient identification and Lemma 2(i) (`\label{lemma_J_geometry}`) from
Section 3 (`\label{section_policy_level}`) of Jhojan A. Rodriguez-Gil and César A. Uribe,
*Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR*
(`arXiv:2604.22138v2`, `main.tex`, up to `\end{document}`),
proved entirely under standard Lean axioms:

- Differentiability of the expected discounted LQR objective
  `μ ↦ expectedCost a b q r γ ρ (twoGainPolicy μ)` with asymmetric gradient
  `policyGrad a b q r γ σ₁Sq σ₂Sq μ` (`hasGradientAt_expectedCost`).
- Lemma 2(i): Lipschitz continuity of `policyGrad` on `safeSet a b δ`
  (`exists_lipschitz_policyGrad`) and the quadratic descent upper bound
  (`expectedCost_sub_le_linear_add_quad`).
- Occupancy indicator integrability and summability (`occupancy_indicator_props`) and the
  performance-difference series (`expectedCost_sub_eq_tsum_stateActionValue`).

## Main declarations

- `Papers.«arxiv-2604.22138».hasGradientAt_expectedCost`,
  `Papers.«arxiv-2604.22138».exists_lipschitz_policyGrad`,
  `Papers.«arxiv-2604.22138».expectedCost_sub_le_linear_add_quad`,
  `Papers.«arxiv-2604.22138».occupancy_indicator_props`,
  `Papers.«arxiv-2604.22138».expectedCost_sub_eq_tsum_stateActionValue`.

## Source correspondence

- `main.tex` (Section 3 `\label{section_policy_level}`, Lemma 2
  `\label{lemma_J_geometry}`):
  - Gradient identification: `hasGradientAt_expectedCost`.
  - Lemma 2(i): `exists_lipschitz_policyGrad`, `expectedCost_sub_le_linear_add_quad`.
  - Trajectory occupancy and performance-difference utilities: `occupancy_indicator_props`,
    `expectedCost_sub_eq_tsum_stateActionValue`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real Topology
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

/-! ### Cramer representation and directional differentiability of value coefficients -/

private def cramerValCoeff1 (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let p₂ := (max 0 (a + b * μ 1)) ^ 2
  let n₁ := (max 0 (-(a + b * μ 0))) ^ 2
  let f₁ := q + r * μ 0 ^ 2
  let f₂ := q + r * μ 1 ^ 2
  ((1 - γ * p₂) * f₁ + γ * n₁ * f₂) / transitionDet a b γ μ

private def cramerValCoeff2 (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let p₁ := (max 0 (a + b * μ 0)) ^ 2
  let n₂ := (max 0 (-(a + b * μ 1))) ^ 2
  let f₁ := q + r * μ 0 ^ 2
  let f₂ := q + r * μ 1 ^ 2
  (γ * n₂ * f₁ + (1 - γ * p₁) * f₂) / transitionDet a b γ μ

private lemma valueCoeffVec_eq_cramer {a b q r γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    valueCoeff1 a b q r γ μ = cramerValCoeff1 a b q r γ μ ∧
      valueCoeff2 a b q r γ μ = cramerValCoeff2 a b q r γ μ := by
  have hd_ne : transitionDet a b γ μ ≠ 0 := (transitionDet_pos hγ0 ha0 ha1).ne'
  set P : Fin 2 → ℝ := ![cramerValCoeff1 a b q r γ μ, cramerValCoeff2 a b q r γ μ]
  have hsys : (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P = stageCostVec q r μ := by
    have hmul (i : Fin 2) :
        ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P) i =
          P i - γ * (closedLoopTransitionMatrix a b μ i 0 * P 0 +
            closedLoopTransitionMatrix a b μ i 1 * P 1) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hd_def := transitionDet_def a b γ μ
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hmul 0, closedLoopTransitionMatrix_zero_zero, closedLoopTransitionMatrix_zero_one,
        stageCostVec_zero]
      dsimp [P, cramerValCoeff1, cramerValCoeff2]
      field_simp [hd_ne]
      rw [hd_def]
      ring
    · rw [hmul 1, closedLoopTransitionMatrix_one_zero, closedLoopTransitionMatrix_one_one,
        stageCostVec_one]
      dsimp [P, cramerValCoeff1, cramerValCoeff2]
      field_simp [hd_ne]
      rw [hd_def]
      ring
  have huniq := valueCoeffVec_unique_of_mulVec_eq (q := q) (r := r) hγ0 ha0 ha1 hsys
  exact ⟨(congrFun huniq 0).symm, (congrFun huniq 1).symm⟩

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦ μ i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun μ : EuclideanSpace ℝ (Fin 2) ↦ μ i) :=
  (contDiff_coord i).continuous

private lemma contDiff_posActSq (a b : ℝ) (i : Fin 2) :
    ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦ (max 0 (a + b * μ i)) ^ 2) :=
  contDiff_posPartSq.comp (contDiff_const.add (contDiff_const.mul (contDiff_coord i)))

private lemma contDiff_negActSq (a b : ℝ) (i : Fin 2) :
    ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦ (max 0 (-(a + b * μ i))) ^ 2) :=
  contDiff_posPartSq.comp
    (contDiff_const.add (contDiff_const.mul (contDiff_coord i))).neg

private lemma contDiff_transitionDet (a b γ : ℝ) :
    ContDiff ℝ 1 (transitionDet a b γ) := by
  have heq : transitionDet a b γ = fun μ : EuclideanSpace ℝ (Fin 2) ↦
      (1 - γ * (max 0 (a + b * μ 0)) ^ 2) * (1 - γ * (max 0 (a + b * μ 1)) ^ 2) -
        γ ^ 2 * (max 0 (-(a + b * μ 0))) ^ 2 * (max 0 (-(a + b * μ 1))) ^ 2 :=
    funext (transitionDet_def a b γ)
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦
      1 - γ * (max 0 (a + b * μ 0)) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_posActSq a b 0))
  have h2 : ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦
      1 - γ * (max 0 (a + b * μ 1)) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_posActSq a b 1))
  have h3 : ContDiff ℝ 1 (fun μ : EuclideanSpace ℝ (Fin 2) ↦
      γ ^ 2 * (max 0 (-(a + b * μ 0))) ^ 2 * (max 0 (-(a + b * μ 1))) ^ 2) :=
    (contDiff_const.mul (contDiff_negActSq a b 0)).mul (contDiff_negActSq a b 1)
  exact (h1.mul h2).sub h3

private lemma isOpen_stabilityDomain (a b γ : ℝ) :
    IsOpen {μ' : EuclideanSpace ℝ (Fin 2) |
      γ * (a + b * μ' 0) ^ 2 < 1 ∧ γ * (a + b * μ' 1) ^ 2 < 1} :=
  IsOpen.inter
    (isOpen_lt (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_coord 0))).pow 2)) continuous_const)
    (isOpen_lt (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_coord 1))).pow 2)) continuous_const)

private lemma contDiffAt_valueCoeff {a b q r γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    ContDiffAt ℝ 1 (valueCoeff1 a b q r γ) μ ∧
      ContDiffAt ℝ 1 (valueCoeff2 a b q r γ) μ := by
  have hnhds : {μ' : EuclideanSpace ℝ (Fin 2) |
      γ * (a + b * μ' 0) ^ 2 < 1 ∧ γ * (a + b * μ' 1) ^ 2 < 1} ∈ 𝓝 μ :=
    (isOpen_stabilityDomain a b γ).mem_nhds ⟨ha0, ha1⟩
  have hd_ne : transitionDet a b γ μ ≠ 0 := (transitionDet_pos hγ0 ha0 ha1).ne'
  have hf1 : ContDiff ℝ 1 (fun μ' : EuclideanSpace ℝ (Fin 2) ↦ q + r * μ' 0 ^ 2) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_coord 0).pow 2))
  have hf2 : ContDiff ℝ 1 (fun μ' : EuclideanSpace ℝ (Fin 2) ↦ q + r * μ' 1 ^ 2) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_coord 1).pow 2))
  have hc1 : ContDiffAt ℝ 1 (cramerValCoeff1 a b q r γ) μ := by
    unfold cramerValCoeff1
    dsimp only
    have hnum : ContDiff ℝ 1 (fun μ' : EuclideanSpace ℝ (Fin 2) ↦
        (1 - γ * (max 0 (a + b * μ' 1)) ^ 2) * (q + r * μ' 0 ^ 2) +
          γ * (max 0 (-(a + b * μ' 0))) ^ 2 * (q + r * μ' 1 ^ 2)) :=
      ((contDiff_const.sub (contDiff_const.mul (contDiff_posActSq a b 1))).mul hf1).add
        ((contDiff_const.mul (contDiff_negActSq a b 0)).mul hf2)
    exact hnum.contDiffAt.div (contDiff_transitionDet a b γ).contDiffAt hd_ne
  have hc2 : ContDiffAt ℝ 1 (cramerValCoeff2 a b q r γ) μ := by
    unfold cramerValCoeff2
    dsimp only
    have hnum : ContDiff ℝ 1 (fun μ' : EuclideanSpace ℝ (Fin 2) ↦
        γ * (max 0 (-(a + b * μ' 1))) ^ 2 * (q + r * μ' 0 ^ 2) +
          (1 - γ * (max 0 (a + b * μ' 0)) ^ 2) * (q + r * μ' 1 ^ 2)) :=
      ((contDiff_const.mul (contDiff_negActSq a b 1)).mul hf1).add
        ((contDiff_const.sub (contDiff_const.mul (contDiff_posActSq a b 0))).mul hf2)
    exact hnum.contDiffAt.div (contDiff_transitionDet a b γ).contDiffAt hd_ne
  refine ⟨hc1.congr_of_eventuallyEq ?_, hc2.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hnhds] with μ' hμ'
    exact (valueCoeffVec_eq_cramer hγ0 hμ'.1 hμ'.2).1
  · filter_upwards [hnhds] with μ' hμ'
    exact (valueCoeffVec_eq_cramer hγ0 hμ'.1 hμ'.2).2

private def basisGain (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  match i with
  | 0 => twoGain 1 0
  | 1 => twoGain 0 1

private lemma hasDerivAt_coord_add_smul_basis (μ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (μ + t • basisGain i) j) (if j = i then 1 else 0) 0 := by
  have heq : (fun t : ℝ ↦ (μ + t • basisGain i) j) =
      fun t : ℝ ↦ μ j + (if j = i then 1 else 0) * t := by
    ext t
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisGain]
    fin_cases i <;> fin_cases j <;> simp [twoGain]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ μ j + (if j = i then 1 else 0) * t)
      ((if j = i then 1 else 0) * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (if j = i then 1 else 0)).const_add (μ j)
  simpa using h1

private lemma hasDerivAt_transitionMatrix_line {a b : ℝ} (μ : EuclideanSpace ℝ (Fin 2))
    (i r c : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) r c)
      (transitionMatrixDeriv a b μ i r c) 0 := by
  have hline (k : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ a + b * (μ + t • basisGain i) k)
        (b * (if k = i then 1 else 0)) 0 :=
    ((hasDerivAt_coord_add_smul_basis μ i k).const_mul b).const_add a
  have hpos (k : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ (max 0 (a + b * (μ + t • basisGain i) k)) ^ 2)
        (2 * b * max 0 (a + b * μ k) * (if k = i then 1 else 0)) 0 := by
    have hcomp := (hasDerivAt_posPartSq (a + b * (μ + (0 : ℝ) • basisGain i) k)).comp
      (0 : ℝ) (hline k)
    simp only [zero_smul, add_zero, Function.comp_def] at hcomp
    convert hcomp using 1
    ring
  have hneg (k : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ (max 0 (-(a + b * (μ + t • basisGain i) k))) ^ 2)
        (-2 * b * max 0 (-(a + b * μ k)) * (if k = i then 1 else 0)) 0 := by
    have hcomp := (hasDerivAt_posPartSq (-(a + b * (μ + (0 : ℝ) • basisGain i) k))).comp
      (0 : ℝ) (hline k).neg
    simp only [zero_smul, add_zero, Function.comp_def] at hcomp
    convert hcomp using 1
    ring
  fin_cases r <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have heq : (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) 0 0) =
        fun t : ℝ ↦ (max 0 (a + b * (μ + t • basisGain i) 0)) ^ 2 :=
      funext fun t ↦ closedLoopTransitionMatrix_zero_zero a b _
    rw [heq]
    convert hpos 0 using 1
    fin_cases i <;> simp [transitionMatrixDeriv]
  · have heq : (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) 0 1) =
        fun t : ℝ ↦ (max 0 (-(a + b * (μ + t • basisGain i) 0))) ^ 2 :=
      funext fun t ↦ closedLoopTransitionMatrix_zero_one a b _
    rw [heq]
    convert hneg 0 using 1
    fin_cases i <;> simp [transitionMatrixDeriv]
  · have heq : (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) 1 0) =
        fun t : ℝ ↦ (max 0 (-(a + b * (μ + t • basisGain i) 1))) ^ 2 :=
      funext fun t ↦ closedLoopTransitionMatrix_one_zero a b _
    rw [heq]
    convert hneg 1 using 1
    fin_cases i <;> simp [transitionMatrixDeriv]
  · have heq : (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) 1 1) =
        fun t : ℝ ↦ (max 0 (a + b * (μ + t • basisGain i) 1)) ^ 2 :=
      funext fun t ↦ closedLoopTransitionMatrix_one_one a b _
    rw [heq]
    convert hpos 1 using 1
    fin_cases i <;> simp [transitionMatrixDeriv]

private lemma hasDerivAt_stageCostVec_line (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2))
    (i k : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ stageCostVec q r (μ + t • basisGain i) k)
      (stageCostVecDeriv r μ i k) 0 := by
  have hsq (k' : Fin 2) : HasDerivAt (fun t : ℝ ↦ ((μ + t • basisGain i) k') ^ 2)
      (2 * μ k' * (if k' = i then 1 else 0)) 0 := by
    have hcomp := (hasDerivAt_pow 2 ((μ + (0 : ℝ) • basisGain i) k')).comp (0 : ℝ)
      (hasDerivAt_coord_add_smul_basis μ i k')
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_smul, add_zero,
      Function.comp_def] at hcomp
    convert hcomp using 1
  have hfull (k' : Fin 2) : HasDerivAt (fun t : ℝ ↦ q + r * ((μ + t • basisGain i) k') ^ 2)
      (2 * r * μ k' * (if k' = i then 1 else 0)) 0 := by
    have h1 := ((hsq k').const_mul r).const_add q
    convert h1 using 1
    ring
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have heq : (fun t : ℝ ↦ stageCostVec q r (μ + t • basisGain i) 0) =
        fun t : ℝ ↦ q + r * ((μ + t • basisGain i) 0) ^ 2 := rfl
    rw [heq]
    convert hfull 0 using 1
    fin_cases i <;> simp [stageCostVecDeriv]
  · have heq : (fun t : ℝ ↦ stageCostVec q r (μ + t • basisGain i) 1) =
        fun t : ℝ ↦ q + r * ((μ + t • basisGain i) 1) ^ 2 := rfl
    rw [heq]
    convert hfull 1 using 1
    fin_cases i <;> simp [stageCostVecDeriv]

private lemma hasDerivAt_valueCoeffVec_line {a b q r γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ valueCoeffVec a b q r γ (μ + t • basisGain i) j)
      (valueCoeffVecDeriv a b q r γ μ i j) 0 := by
  have hcd := contDiffAt_valueCoeff (q := q) (r := r) hγ0 ha0 ha1
  have hdiff0 : DifferentiableAt ℝ (valueCoeff1 a b q r γ) (μ + (0 : ℝ) • basisGain i) := by
    simpa using hcd.1.differentiableAt one_ne_zero
  have hdiff1 : DifferentiableAt ℝ (valueCoeff2 a b q r γ) (μ + (0 : ℝ) • basisGain i) := by
    simpa using hcd.2.differentiableAt one_ne_zero
  have hline_diff : DifferentiableAt ℝ (fun t : ℝ ↦ μ + t • basisGain i) 0 := by
    fun_prop
  have hd_comp (k : Fin 2) :
      DifferentiableAt ℝ (fun t : ℝ ↦ valueCoeffVec a b q r γ (μ + t • basisGain i) k) 0 := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, valueCoeffVec_zero, valueCoeffVec_one]
    · exact hdiff0.comp (0 : ℝ) hline_diff
    · exact hdiff1.comp (0 : ℝ) hline_diff
  let dP : Fin 2 → ℝ := fun k ↦
    deriv (fun t : ℝ ↦ valueCoeffVec a b q r γ (μ + t • basisGain i) k) 0
  have hdP : ∀ k : Fin 2,
      HasDerivAt (fun t : ℝ ↦ valueCoeffVec a b q r γ (μ + t • basisGain i) k) (dP k) 0 :=
    fun k ↦ (hd_comp k).hasDerivAt
  have hcont_line : Continuous (fun t : ℝ ↦ μ + t • basisGain i) := by fun_prop
  have ht_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      γ * (a + b * (μ + t • basisGain i) 0) ^ 2 < 1 ∧
        γ * (a + b * (μ + t • basisGain i) 1) ^ 2 < 1 := by
    have h0 : μ + (0 : ℝ) • basisGain i ∈ {μ' : EuclideanSpace ℝ (Fin 2) |
        γ * (a + b * μ' 0) ^ 2 < 1 ∧ γ * (a + b * μ' 1) ^ 2 < 1} := by
      simpa using And.intro ha0 ha1
    exact hcont_line.continuousAt.preimage_mem_nhds
      ((isOpen_stabilityDomain a b γ).mem_nhds h0)
  have hsys_eq (k : Fin 2) :
      ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ dP) k =
        stageCostVecDeriv r μ i k +
          γ * (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) k := by
    have hprod (c : Fin 2) :
        HasDerivAt
          (fun t : ℝ ↦ closedLoopTransitionMatrix a b (μ + t • basisGain i) k c *
            valueCoeffVec a b q r γ (μ + t • basisGain i) c)
          (transitionMatrixDeriv a b μ i k c * valueCoeffVec a b q r γ μ c +
            closedLoopTransitionMatrix a b μ k c * dP c) 0 := by
      convert (hasDerivAt_transitionMatrix_line (a := a) (b := b) μ i k c).mul (hdP c) using 1
      simp
    have hrow :
        HasDerivAt
          (fun t : ℝ ↦ ((1 - γ • closedLoopTransitionMatrix a b (μ + t • basisGain i)) *ᵥ
            valueCoeffVec a b q r γ (μ + t • basisGain i)) k)
          (dP k - γ * ((transitionMatrixDeriv a b μ i k 0 * valueCoeffVec a b q r γ μ 0 +
              closedLoopTransitionMatrix a b μ k 0 * dP 0) +
            (transitionMatrixDeriv a b μ i k 1 * valueCoeffVec a b q r γ μ 1 +
              closedLoopTransitionMatrix a b μ k 1 * dP 1))) 0 := by
      have heq : (fun t : ℝ ↦ ((1 - γ • closedLoopTransitionMatrix a b (μ + t • basisGain i)) *ᵥ
            valueCoeffVec a b q r γ (μ + t • basisGain i)) k) =
          fun t : ℝ ↦ valueCoeffVec a b q r γ (μ + t • basisGain i) k -
            γ * (closedLoopTransitionMatrix a b (μ + t • basisGain i) k 0 *
                valueCoeffVec a b q r γ (μ + t • basisGain i) 0 +
              closedLoopTransitionMatrix a b (μ + t • basisGain i) k 1 *
                valueCoeffVec a b q r γ (μ + t • basisGain i) 1) := by
        ext t
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (hdP k).sub (((hprod 0).add (hprod 1)).const_mul γ)
    have hev : (fun t : ℝ ↦ stageCostVec q r (μ + t • basisGain i) k) =ᶠ[𝓝 0]
        fun t : ℝ ↦ ((1 - γ • closedLoopTransitionMatrix a b (μ + t • basisGain i)) *ᵥ
          valueCoeffVec a b q r γ (μ + t • basisGain i)) k := by
      filter_upwards [ht_nhds] with t ht
      exact (congrFun (valueCoeffVec_mulVec_eq (q := q) (r := r) hγ0 ht.1 ht.2) k).symm
    have huniq := (hrow.congr_of_eventuallyEq hev).unique
      (hasDerivAt_stageCostVec_line (q := q) (r := r) μ i k)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] at huniq ⊢
    fin_cases k <;> simp at huniq ⊢ <;> split_ifs at huniq ⊢ <;> linarith
  have hvec_eq : (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ dP =
      stageCostVecDeriv r μ i +
        γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ) := by
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact hsys_eq 0
    · exact hsys_eq 1
  have hunit : IsUnit (1 - γ • closedLoopTransitionMatrix a b μ).det := by
    rw [transitionDet_eq_det]
    exact (transitionDet_pos hγ0 ha0 ha1).ne'.isUnit
  have hdP_sol : dP = valueCoeffVecDeriv a b q r γ μ i := by
    rw [valueCoeffVecDeriv, ← hvec_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [← hdP_sol]
  exact hdP j

/-- **Gradient identification (`lemma_J_geometry`)**: at every `μ` in the open stability domain
`{μ | γ * (a + b * μ 0)^2 < 1 ∧ γ * (a + b * μ 1)^2 < 1}`, the expected discounted LQR cost
`ν ↦ expectedCost a b q r γ ρ (twoGainPolicy ν)` is differentiable with Euclidean gradient
`policyGrad a b q r γ σ₁Sq σ₂Sq μ`. -/
theorem hasGradientAt_expectedCost {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    HasGradientAt
      (fun ν : EuclideanSpace ℝ (Fin 2) ↦ expectedCost a b q r γ ρ (twoGainPolicy ν))
      (policyGrad a b q r γ σ₁Sq σ₂Sq μ) μ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ν ↦ expectedCost a b q r γ ρ (twoGainPolicy ν)
  have hnhds : {μ' : EuclideanSpace ℝ (Fin 2) |
      γ * (a + b * μ' 0) ^ 2 < 1 ∧ γ * (a + b * μ' 1) ^ 2 < 1} ∈ 𝓝 μ :=
    (isOpen_stabilityDomain a b γ).mem_nhds ⟨ha0, ha1⟩
  have hcd := contDiffAt_valueCoeff (q := q) (r := r) hγ0 ha0 ha1
  have hF_cd : ContDiffAt ℝ 1 F μ := by
    refine ((hcd.1.const_smul σ₁Sq).add (hcd.2.const_smul σ₂Sq)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with μ' hμ'
    exact expectedCost_twoGainPolicy hρ hγ0 hμ'.1 hμ'.2
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F μ) μ :=
    (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hdir (i : Fin 2) :
      fderiv ℝ F μ (basisGain i) = policyGrad a b q r γ σ₁Sq σ₂Sq μ i := by
    have hline : HasDerivAt (fun t : ℝ ↦ μ + t • basisGain i) (basisGain i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisGain i)).const_add μ
    have hF_fderiv0 : HasFDerivAt F (fderiv ℝ F μ) (μ + (0 : ℝ) • basisGain i) := by
      simpa using hF_fderiv
    have hf1 : HasDerivAt (fun t : ℝ ↦ F (μ + t • basisGain i))
        (fderiv ℝ F μ (basisGain i)) 0 := by
      simpa [Function.comp_def] using hF_fderiv0.comp_hasDerivAt (0 : ℝ) hline
    have hd0 := hasDerivAt_valueCoeffVec_line (q := q) (r := r) hγ0 ha0 ha1 i 0
    have hd1 := hasDerivAt_valueCoeffVec_line (q := q) (r := r) hγ0 ha0 ha1 i 1
    have hf2 : HasDerivAt (fun t : ℝ ↦ F (μ + t • basisGain i))
        (σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0 +
          σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1) 0 := by
      refine ((hd0.const_mul σ₁Sq).add (hd1.const_mul σ₂Sq)).congr_of_eventuallyEq ?_
      have hcont_line : Continuous (fun t : ℝ ↦ μ + t • basisGain i) := by fun_prop
      have ht_nhds : ∀ᶠ t : ℝ in 𝓝 0,
          γ * (a + b * (μ + t • basisGain i) 0) ^ 2 < 1 ∧
            γ * (a + b * (μ + t • basisGain i) 1) ^ 2 < 1 := by
        have h0 : μ + (0 : ℝ) • basisGain i ∈ {μ' : EuclideanSpace ℝ (Fin 2) |
            γ * (a + b * μ' 0) ^ 2 < 1 ∧ γ * (a + b * μ' 1) ^ 2 < 1} := by
          simpa using And.intro ha0 ha1
        exact hcont_line.continuousAt.preimage_mem_nhds
          ((isOpen_stabilityDomain a b γ).mem_nhds h0)
      filter_upwards [ht_nhds] with t ht
      exact expectedCost_twoGainPolicy hρ hγ0 ht.1 ht.2
    have heq := hf1.unique hf2
    rw [heq, policyGrad_def]
    fin_cases i <;> simp
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hF_fderiv using 1
  ext v
  have hv_decomp : v = v 0 • basisGain 0 + v 1 • basisGain 1 := by
    ext k
    fin_cases k <;> simp [basisGain, twoGain]
  calc
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (policyGrad a b q r γ σ₁Sq σ₂Sq μ)) v
        = inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq μ) v :=
          InnerProductSpace.toDual_apply_apply
    _ = policyGrad a b q r γ σ₁Sq σ₂Sq μ 0 * v 0 +
          policyGrad a b q r γ σ₁Sq σ₂Sq μ 1 * v 1 := inner_twoGain_eq _ _
    _ = v 0 * fderiv ℝ F μ (basisGain 0) + v 1 * fderiv ℝ F μ (basisGain 1) := by
          rw [hdir 0, hdir 1]; ring
    _ = fderiv ℝ F μ (v 0 • basisGain 0 + v 1 • basisGain 1) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = fderiv ℝ F μ v := by rw [← hv_decomp]

/-! ### Lemma 2(i): Lipschitz smoothness of `policyGrad` on `safeSet a b δ` -/

private def IsBoundedLip (a b δ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ μ ∈ safeSet a b δ, |g μ| ≤ B) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      |g μ₁ - g μ₂| ≤ L * ‖μ₁ - μ₂‖)

private lemma isBoundedLip_const (a b δ c : ℝ) :
    IsBoundedLip a b δ (fun _ ↦ c) :=
  ⟨⟨|c|, abs_nonneg c, fun _ _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

private lemma isBoundedLip_coord {a b δ : ℝ} (hb : b ≠ 0) (hδ2 : δ < 2) (i : Fin 2) :
    IsBoundedLip a b δ (fun μ ↦ μ i) := by
  have hB0 : 0 ≤ maxGainBound a b δ := by
    rw [maxGainBound_def]
    exact div_nonneg (by linarith [abs_nonneg a]) (abs_nonneg b)
  refine ⟨⟨maxGainBound a b δ, hB0, fun μ hμ ↦ ?_⟩, ⟨1, zero_le_one, fun μ₁ _ μ₂ _ ↦ ?_⟩⟩
  · have hK := abs_gain_le_maxGainBound hb hμ
    fin_cases i
    · exact hK.1
    · exact hK.2
  · rw [one_mul, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sub_sq_eq]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)

private lemma IsBoundedLip.add {a b δ : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsBoundedLip a b δ g₁) (h₂ : IsBoundedLip a b δ g₂) :
    IsBoundedLip a b δ (fun μ ↦ g₁ μ + g₂ μ) := by
  rcases h₁ with ⟨⟨B₁, hB₁0, hB₁⟩, ⟨L₁, hL₁0, hL₁⟩⟩
  rcases h₂ with ⟨⟨B₂, hB₂0, hB₂⟩, ⟨L₂, hL₂0, hL₂⟩⟩
  refine ⟨⟨B₁ + B₂, add_nonneg hB₁0 hB₂0, fun μ hμ ↦
      (abs_add_le _ _).trans (add_le_add (hB₁ μ hμ) (hB₂ μ hμ))⟩,
    ⟨L₁ + L₂, add_nonneg hL₁0 hL₂0, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
  calc
    |(g₁ μ₁ + g₂ μ₁) - (g₁ μ₂ + g₂ μ₂)|
        = |(g₁ μ₁ - g₁ μ₂) + (g₂ μ₁ - g₂ μ₂)| := by ring_nf
    _ ≤ |g₁ μ₁ - g₁ μ₂| + |g₂ μ₁ - g₂ μ₂| := abs_add_le _ _
    _ ≤ L₁ * ‖μ₁ - μ₂‖ + L₂ * ‖μ₁ - μ₂‖ :=
          add_le_add (hL₁ μ₁ hμ₁ μ₂ hμ₂) (hL₂ μ₁ hμ₁ μ₂ hμ₂)
    _ = (L₁ + L₂) * ‖μ₁ - μ₂‖ := by ring

private lemma IsBoundedLip.neg {a b δ : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsBoundedLip a b δ g) :
    IsBoundedLip a b δ (fun μ ↦ -g μ) := by
  rcases h with ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩
  refine ⟨⟨B, hB0, fun μ hμ ↦ by rw [abs_neg]; exact hB μ hμ⟩,
    ⟨L, hL0, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
  rw [show -g μ₁ - -g μ₂ = -(g μ₁ - g μ₂) by ring, abs_neg]
  exact hL μ₁ hμ₁ μ₂ hμ₂

private lemma IsBoundedLip.sub {a b δ : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsBoundedLip a b δ g₁) (h₂ : IsBoundedLip a b δ g₂) :
    IsBoundedLip a b δ (fun μ ↦ g₁ μ - g₂ μ) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

private lemma IsBoundedLip.mul {a b δ : ℝ} {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsBoundedLip a b δ g₁) (h₂ : IsBoundedLip a b δ g₂) :
    IsBoundedLip a b δ (fun μ ↦ g₁ μ * g₂ μ) := by
  rcases h₁ with ⟨⟨B₁, hB₁0, hB₁⟩, ⟨L₁, hL₁0, hL₁⟩⟩
  rcases h₂ with ⟨⟨B₂, hB₂0, hB₂⟩, ⟨L₂, hL₂0, hL₂⟩⟩
  refine ⟨⟨B₁ * B₂, mul_nonneg hB₁0 hB₂0, fun μ hμ ↦ by
      rw [abs_mul]; exact mul_le_mul (hB₁ μ hμ) (hB₂ μ hμ) (abs_nonneg _) hB₁0⟩,
    ⟨L₁ * B₂ + B₁ * L₂, by positivity, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
  calc
    |g₁ μ₁ * g₂ μ₁ - g₁ μ₂ * g₂ μ₂|
        = |(g₁ μ₁ - g₁ μ₂) * g₂ μ₁ + g₁ μ₂ * (g₂ μ₁ - g₂ μ₂)| := by ring_nf
    _ ≤ |(g₁ μ₁ - g₁ μ₂) * g₂ μ₁| + |g₁ μ₂ * (g₂ μ₁ - g₂ μ₂)| := abs_add_le _ _
    _ = |g₁ μ₁ - g₁ μ₂| * |g₂ μ₁| + |g₁ μ₂| * |g₂ μ₁ - g₂ μ₂| := by
          rw [abs_mul, abs_mul]
    _ ≤ (L₁ * ‖μ₁ - μ₂‖) * B₂ + B₁ * (L₂ * ‖μ₁ - μ₂‖) :=
          add_le_add
            (mul_le_mul (hL₁ μ₁ hμ₁ μ₂ hμ₂) (hB₂ μ₁ hμ₁) (abs_nonneg _) (by positivity))
            (mul_le_mul (hB₁ μ₂ hμ₂) (hL₂ μ₁ hμ₁ μ₂ hμ₂) (abs_nonneg _) hB₁0)
    _ = (L₁ * B₂ + B₁ * L₂) * ‖μ₁ - μ₂‖ := by ring

private lemma IsBoundedLip.const_mul {a b δ : ℝ} (c : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsBoundedLip a b δ g) :
    IsBoundedLip a b δ (fun μ ↦ c * g μ) :=
  (isBoundedLip_const a b δ c).mul h

private lemma IsBoundedLip.max_zero {a b δ : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsBoundedLip a b δ g) :
    IsBoundedLip a b δ (fun μ ↦ max 0 (g μ)) := by
  rcases h with ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩
  refine ⟨⟨B, hB0, fun μ hμ ↦ ?_⟩, ⟨L, hL0, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
  · have hle : |max 0 (g μ)| ≤ |g μ| := by
      rcases le_total 0 (g μ) with hg | hg
      · rw [max_eq_right hg]
      · rw [max_eq_left hg, abs_zero]; exact abs_nonneg _
    exact hle.trans (hB μ hμ)
  · have hlip : |max 0 (g μ₁) - max 0 (g μ₂)| ≤ |g μ₁ - g μ₂| := by
      rcases le_total 0 (g μ₁) with h1 | h1 <;> rcases le_total 0 (g μ₂) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]
      · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
        exact abs_nonneg _
    exact hlip.trans (hL μ₁ hμ₁ μ₂ hμ₂)

private lemma IsBoundedLip.inv_of_pos {a b δ : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsBoundedLip a b δ g) {c : ℝ} (hc : 0 < c) (hlow : ∀ μ ∈ safeSet a b δ, c ≤ g μ) :
    IsBoundedLip a b δ (fun μ ↦ (g μ)⁻¹) := by
  rcases h with ⟨_, ⟨L, hL0, hL⟩⟩
  refine ⟨⟨c⁻¹, inv_nonneg.mpr hc.le, fun μ hμ ↦ ?_⟩,
    ⟨L / c ^ 2, by positivity, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
  · have hg : 0 < g μ := hc.trans_le (hlow μ hμ)
    rw [abs_of_pos (inv_pos.mpr hg)]
    exact inv_anti₀ hc (hlow μ hμ)
  · have hg1 : 0 < g μ₁ := hc.trans_le (hlow μ₁ hμ₁)
    have hg2 : 0 < g μ₂ := hc.trans_le (hlow μ₂ hμ₂)
    have hdiff : |(g μ₁)⁻¹ - (g μ₂)⁻¹| = |g μ₂ - g μ₁| / (g μ₁ * g μ₂) := by
      rw [inv_sub_inv hg1.ne' hg2.ne', abs_div, abs_of_pos (mul_pos hg1 hg2)]
    rw [hdiff]
    have hprod : c ^ 2 ≤ g μ₁ * g μ₂ := by
      calc
        c ^ 2 = c * c := sq c
        _ ≤ g μ₁ * g μ₂ := mul_le_mul (hlow μ₁ hμ₁) (hlow μ₂ hμ₂) hc.le hg1.le
    calc
      |g μ₂ - g μ₁| / (g μ₁ * g μ₂)
          ≤ (L * ‖μ₂ - μ₁‖) / c ^ 2 :=
            div_le_div₀ (by positivity) (hL μ₂ hμ₂ μ₁ hμ₁) (sq_pos_of_pos hc) hprod
      _ = (L / c ^ 2) * ‖μ₁ - μ₂‖ := by rw [norm_sub_rev]; ring

private lemma isBoundedLip_policyGrad_coord {a b q r γ σ₁Sq σ₂Sq δ : ℝ}
    (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 ≤ r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (k : Fin 2) :
    IsBoundedLip a b δ (fun μ ↦ policyGrad a b q r γ σ₁Sq σ₂Sq μ k) := by
  have hcoord (i : Fin 2) : IsBoundedLip a b δ (fun μ ↦ μ i) :=
    isBoundedLip_coord hb hδ2 i
  have hact (i : Fin 2) : IsBoundedLip a b δ (fun μ ↦ a + b * μ i) :=
    (isBoundedLip_const a b δ a).add ((hcoord i).const_mul b)
  have hpos (i : Fin 2) : IsBoundedLip a b δ (fun μ ↦ (max 0 (a + b * μ i)) ^ 2) := by
    have hm := (hact i).max_zero
    simpa [sq] using hm.mul hm
  have hneg (i : Fin 2) : IsBoundedLip a b δ (fun μ ↦ (max 0 (-(a + b * μ i))) ^ 2) := by
    have hm := (hact i).neg.max_zero
    simpa [sq] using hm.mul hm
  have hdet_lip : IsBoundedLip a b δ (fun μ ↦ transitionDet a b γ μ) := by
    have heq : (fun μ ↦ transitionDet a b γ μ) = fun μ ↦
        (1 - γ * (max 0 (a + b * μ 0)) ^ 2) * (1 - γ * (max 0 (a + b * μ 1)) ^ 2) -
          γ ^ 2 * (max 0 (-(a + b * μ 0))) ^ 2 * (max 0 (-(a + b * μ 1))) ^ 2 :=
      funext (transitionDet_def a b γ)
    rw [heq]
    have h1 := (isBoundedLip_const a b δ 1).sub ((hpos 0).const_mul γ)
    have h2 := (isBoundedLip_const a b δ 1).sub ((hpos 1).const_mul γ)
    have h3 := ((hneg 0).const_mul (γ ^ 2)).mul (hneg 1)
    exact (h1.mul h2).sub h3
  have hc_pos : 0 < (1 - γ * (1 - δ / 2) ^ 2) ^ 2 := by
    have hM0 : 0 < 1 - δ / 2 := by linarith
    have hM1 : 1 - δ / 2 < 1 := by linarith
    have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
    have hd0 : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by nlinarith
    exact sq_pos_of_pos hd0
  have hdet_inv : IsBoundedLip a b δ (fun μ ↦ (transitionDet a b γ μ)⁻¹) :=
    hdet_lip.inv_of_pos hc_pos fun μ hμ ↦ (transitionDet_ge_on_safeSet hγ0 hγ1 hδ0 hδ2 hμ).2
  have hf (i : Fin 2) : IsBoundedLip a b δ (fun μ ↦ q + r * μ i ^ 2) := by
    have hB : 0 ≤ maxStageCost a b q r δ := by
      rw [maxStageCost_def]
      exact add_nonneg hq (mul_nonneg hr (sq_nonneg _))
    have hKmax : 0 ≤ maxGainBound a b δ := by
      rw [maxGainBound_def]
      exact div_nonneg (by linarith [abs_nonneg a]) (abs_nonneg b)
    refine ⟨⟨maxStageCost a b q r δ, hB, fun μ hμ ↦ ?_⟩,
      ⟨2 * r * maxGainBound a b δ, by positivity, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
    · have hK := abs_gain_le_maxGainBound hb hμ
      have hKi : |μ i| ≤ maxGainBound a b δ := by fin_cases i <;> [exact hK.1; exact hK.2]
      have hnn : 0 ≤ q + r * μ i ^ 2 := by positivity
      rw [abs_of_nonneg hnn, maxStageCost_def, ← sq_abs (μ i)]
      gcongr
    · have hK1 := abs_gain_le_maxGainBound hb hμ₁
      have hK2 := abs_gain_le_maxGainBound hb hμ₂
      have h1 : |μ₁ i| ≤ maxGainBound a b δ := by fin_cases i <;> [exact hK1.1; exact hK1.2]
      have h2 : |μ₂ i| ≤ maxGainBound a b δ := by fin_cases i <;> [exact hK2.1; exact hK2.2]
      have hdiff : |μ₁ i - μ₂ i| ≤ ‖μ₁ - μ₂‖ := by
        rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sub_sq_eq]
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have hsum : |μ₁ i + μ₂ i| ≤ 2 * maxGainBound a b δ :=
        (abs_add_le _ _).trans (by linarith)
      calc
        |(q + r * μ₁ i ^ 2) - (q + r * μ₂ i ^ 2)|
            = |r * (μ₁ i + μ₂ i) * (μ₁ i - μ₂ i)| := by ring_nf
        _ = r * |μ₁ i + μ₂ i| * |μ₁ i - μ₂ i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hr]
        _ ≤ r * (2 * maxGainBound a b δ) * ‖μ₁ - μ₂‖ := by gcongr
        _ = (2 * r * maxGainBound a b δ) * ‖μ₁ - μ₂‖ := by ring
  have hP (j : Fin 2) : IsBoundedLip a b δ (fun μ ↦ valueCoeffVec a b q r γ μ j) := by
    have hcr_lip : IsBoundedLip a b δ
        (fun μ ↦ if j = 0 then cramerValCoeff1 a b q r γ μ else cramerValCoeff2 a b q r γ μ) := by
      fin_cases j
      · unfold cramerValCoeff1
        dsimp only
        have hnum := (((isBoundedLip_const a b δ 1).sub ((hpos 1).const_mul γ)).mul
          (hf 0)).add (((hneg 0).const_mul γ).mul (hf 1))
        simpa [div_eq_mul_inv] using hnum.mul hdet_inv
      · unfold cramerValCoeff2
        dsimp only
        have hnum := (((hneg 1).const_mul γ).mul (hf 0)).add
          (((isBoundedLip_const a b δ 1).sub ((hpos 0).const_mul γ)).mul (hf 1))
        simpa [div_eq_mul_inv] using hnum.mul hdet_inv
    have hmatch_eq {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
        valueCoeffVec a b q r γ μ j =
          if j = 0 then cramerValCoeff1 a b q r γ μ else cramerValCoeff2 a b q r γ μ := by
      have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
      have hcr := valueCoeffVec_eq_cramer (q := q) (r := r) hγ0 ha.1 ha.2
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, valueCoeffVec_zero, valueCoeffVec_one,
        ↓reduceIte, one_ne_zero]
      · exact hcr.1
      · exact hcr.2
    rcases hcr_lip with ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩
    refine ⟨⟨B, hB0, fun μ hμ ↦ ?_⟩, ⟨L, hL0, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
    · change |valueCoeffVec a b q r γ μ j| ≤ B
      rw [hmatch_eq hμ]
      exact hB μ hμ
    · change |valueCoeffVec a b q r γ μ₁ j - valueCoeffVec a b q r γ μ₂ j| ≤ L * ‖μ₁ - μ₂‖
      rw [hmatch_eq hμ₁, hmatch_eq hμ₂]
      exact hL μ₁ hμ₁ μ₂ hμ₂
  have hMinv (r' c' : Fin 2) :
      IsBoundedLip a b δ
        (fun μ ↦ (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ r' c') := by
    have hnum : IsBoundedLip a b δ (fun μ ↦ match r', c' with
        | 0, 0 => 1 - γ * (max 0 (a + b * μ 1)) ^ 2
        | 0, 1 => γ * (max 0 (-(a + b * μ 0))) ^ 2
        | 1, 0 => γ * (max 0 (-(a + b * μ 1))) ^ 2
        | 1, 1 => 1 - γ * (max 0 (a + b * μ 0)) ^ 2) := by
      fin_cases r' <;> fin_cases c'
      · exact (isBoundedLip_const a b δ 1).sub ((hpos 1).const_mul γ)
      · exact (hneg 0).const_mul γ
      · exact (hneg 1).const_mul γ
      · exact (isBoundedLip_const a b δ 1).sub ((hpos 0).const_mul γ)
    rcases hnum.mul hdet_inv with ⟨⟨B, hB0, hB⟩, ⟨L, hL0, hL⟩⟩
    refine ⟨⟨B, hB0, fun μ hμ ↦ ?_⟩, ⟨L, hL0, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
    · dsimp only
      have ha_c := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
      rw [inv_one_sub_transitionMatrix_apply hγ0 ha_c.1 ha_c.2, div_eq_mul_inv]
      exact hB μ hμ
    · dsimp only
      have ha₁ := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ₁
      have ha₂ := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ₂
      rw [inv_one_sub_transitionMatrix_apply hγ0 ha₁.1 ha₁.2,
        inv_one_sub_transitionMatrix_apply hγ0 ha₂.1 ha₂.2, div_eq_mul_inv, div_eq_mul_inv]
      exact hL μ₁ hμ₁ μ₂ hμ₂
  have hAderiv (i r' c' : Fin 2) :
      IsBoundedLip a b δ (fun μ ↦ transitionMatrixDeriv a b μ i r' c') := by
    fin_cases i <;> fin_cases r' <;> fin_cases c' <;>
      simp only [Fin.zero_eta, Fin.mk_one, transitionMatrixDeriv, Matrix.of_apply]
    · exact (hact 0).max_zero.const_mul (2 * b)
    · exact (hact 0).neg.max_zero.const_mul (-2 * b)
    · exact isBoundedLip_const a b δ 0
    · exact isBoundedLip_const a b δ 0
    · exact isBoundedLip_const a b δ 0
    · exact isBoundedLip_const a b δ 0
    · exact (hact 1).neg.max_zero.const_mul (-2 * b)
    · exact (hact 1).max_zero.const_mul (2 * b)
  have hfderiv (i r' : Fin 2) :
      IsBoundedLip a b δ (fun μ ↦ stageCostVecDeriv r μ i r') := by
    fin_cases i <;> fin_cases r' <;> simp only [Fin.zero_eta, Fin.mk_one, stageCostVecDeriv]
    · exact (hcoord 0).const_mul (2 * r)
    · exact isBoundedLip_const a b δ 0
    · exact isBoundedLip_const a b δ 0
    · exact (hcoord 1).const_mul (2 * r)
  have hrhs (i r' : Fin 2) :
      IsBoundedLip a b δ (fun μ ↦
        (stageCostVecDeriv r μ i +
          γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)) r') := by
    have heq : (fun μ ↦ (stageCostVecDeriv r μ i +
          γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)) r') =
        fun μ ↦ stageCostVecDeriv r μ i r' +
          γ * (transitionMatrixDeriv a b μ i r' 0 * valueCoeffVec a b q r γ μ 0 +
            transitionMatrixDeriv a b μ i r' 1 * valueCoeffVec a b q r γ μ 1) := by
      ext μ
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact (hfderiv i r').add
      ((((hAderiv i r' 0).mul (hP 0)).add ((hAderiv i r' 1).mul (hP 1))).const_mul γ)
  have hdP (i j : Fin 2) :
      IsBoundedLip a b δ (fun μ ↦ valueCoeffVecDeriv a b q r γ μ i j) := by
    have heq : (fun μ ↦ valueCoeffVecDeriv a b q r γ μ i j) =
        fun μ ↦ (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ j 0 *
            (stageCostVecDeriv r μ i +
              γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)) 0 +
          (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ j 1 *
            (stageCostVecDeriv r μ i +
              γ • (transitionMatrixDeriv a b μ i *ᵥ valueCoeffVec a b q r γ μ)) 1 := by
      ext μ
      simp [valueCoeffVecDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact ((hMinv j 0).mul (hrhs i 0)).add ((hMinv j 1).mul (hrhs i 1))
  have hgrad_comb (i : Fin 2) :
      IsBoundedLip a b δ (fun μ ↦
        σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0 +
          σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1) := by
    rcases hdP i 0 with ⟨⟨B₀, hB₀, hB₀_le⟩, ⟨L₀, hL₀, hL₀_le⟩⟩
    rcases hdP i 1 with ⟨⟨B₁, hB₁, hB₁_le⟩, ⟨L₁, hL₁, hL₁_le⟩⟩
    refine ⟨⟨σ₁Sq * B₀ + σ₂Sq * B₁, by positivity, fun μ hμ ↦ ?_⟩,
      ⟨σ₁Sq * L₀ + σ₂Sq * L₁, by positivity, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩⟩
    · calc
        |σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0 +
            σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1|
            ≤ |σ₁Sq * valueCoeffVecDeriv a b q r γ μ i 0| +
                |σ₂Sq * valueCoeffVecDeriv a b q r γ μ i 1| := abs_add_le _ _
        _ = σ₁Sq * |valueCoeffVecDeriv a b q r γ μ i 0| +
              σ₂Sq * |valueCoeffVecDeriv a b q r γ μ i 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hσ₁, abs_of_nonneg hσ₂]
        _ ≤ σ₁Sq * B₀ + σ₂Sq * B₁ := by gcongr; exacts [hB₀_le μ hμ, hB₁_le μ hμ]
    · calc
        |(σ₁Sq * valueCoeffVecDeriv a b q r γ μ₁ i 0 +
            σ₂Sq * valueCoeffVecDeriv a b q r γ μ₁ i 1) -
          (σ₁Sq * valueCoeffVecDeriv a b q r γ μ₂ i 0 +
            σ₂Sq * valueCoeffVecDeriv a b q r γ μ₂ i 1)|
            = |σ₁Sq * (valueCoeffVecDeriv a b q r γ μ₁ i 0 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 0) +
                σ₂Sq * (valueCoeffVecDeriv a b q r γ μ₁ i 1 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 1)| := by ring_nf
        _ ≤ |σ₁Sq * (valueCoeffVecDeriv a b q r γ μ₁ i 0 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 0)| +
              |σ₂Sq * (valueCoeffVecDeriv a b q r γ μ₁ i 1 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 1)| := abs_add_le _ _
        _ = σ₁Sq * |valueCoeffVecDeriv a b q r γ μ₁ i 0 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 0| +
              σ₂Sq * |valueCoeffVecDeriv a b q r γ μ₁ i 1 -
                  valueCoeffVecDeriv a b q r γ μ₂ i 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hσ₁, abs_of_nonneg hσ₂]
        _ ≤ σ₁Sq * (L₀ * ‖μ₁ - μ₂‖) + σ₂Sq * (L₁ * ‖μ₁ - μ₂‖) := by
              gcongr
              · exact hL₀_le μ₁ hμ₁ μ₂ hμ₂
              · exact hL₁_le μ₁ hμ₁ μ₂ hμ₂
        _ = (σ₁Sq * L₀ + σ₂Sq * L₁) * ‖μ₁ - μ₂‖ := by ring
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, policyGrad_def, twoGain_apply_zero,
    twoGain_apply_one]
  · exact hgrad_comb 0
  · exact hgrad_comb 1

/-- **Lemma 2(i) (`lemma_J_geometry`), Lipschitz continuity of `policyGrad`**:
there exists `L_μ > 0` such that `‖policyGrad ... μ₁ - policyGrad ... μ₂‖ ≤ L_μ * ‖μ₁ - μ₂‖`
for all `μ₁, μ₂ ∈ safeSet a b δ`. -/
theorem exists_lipschitz_policyGrad {a b q r γ σ₁Sq σ₂Sq δ : ℝ}
    (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 ≤ r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hσD : 0 < σ₁Sq + σ₂Sq) :
    ∃ L_μ : ℝ, 0 < L_μ ∧
      ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
          L_μ * ‖μ₁ - μ₂‖ := by
  rcases (isBoundedLip_policyGrad_coord (a := a) (b := b) (q := q) (r := r) (γ := γ)
    (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (δ := δ) hb hq hr hγ0 hγ1 hδ0 hδ2 hσ₁ hσ₂ 0).2 with
    ⟨L₀, hL₀0, hL₀⟩
  rcases (isBoundedLip_policyGrad_coord (a := a) (b := b) (q := q) (r := r) (γ := γ)
    (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (δ := δ) hb hq hr hγ0 hγ1 hδ0 hδ2 hσ₁ hσ₂ 1).2 with
    ⟨L₁, hL₁0, hL₁⟩
  refine ⟨L₀ + L₁ + (σ₁Sq + σ₂Sq), by linarith, fun μ₁ hμ₁ μ₂ hμ₂ ↦ ?_⟩
  have hsq : ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ^ 2 ≤
      ((L₀ + L₁ + (σ₁Sq + σ₂Sq)) * ‖μ₁ - μ₂‖) ^ 2 := by
    rw [norm_sub_sq_eq]
    have h0 := hL₀ μ₁ hμ₁ μ₂ hμ₂
    have h1 := hL₁ μ₁ hμ₁ μ₂ hμ₂
    have h0sq :
        (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ 0 - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂ 0) ^ 2 ≤
          (L₀ * ‖μ₁ - μ₂‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ 0 -
        policyGrad a b q r γ σ₁Sq σ₂Sq μ₂ 0)]) h0
    have h1sq :
        (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ 1 - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂ 1) ^ 2 ≤
          (L₁ * ‖μ₁ - μ₂‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ 1 -
        policyGrad a b q r γ σ₁Sq σ₂Sq μ₂ 1)]) h1
    have hLsum : L₀ ^ 2 + L₁ ^ 2 ≤ (L₀ + L₁ + (σ₁Sq + σ₂Sq)) ^ 2 := by
      nlinarith [mul_nonneg hL₀0 hL₁0, hσD]
    have hmul : (L₀ ^ 2 + L₁ ^ 2) * ‖μ₁ - μ₂‖ ^ 2 ≤
        (L₀ + L₁ + (σ₁Sq + σ₂Sq)) ^ 2 * ‖μ₁ - μ₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hLsum (sq_nonneg _)
    linarith [show (L₀ * ‖μ₁ - μ₂‖) ^ 2 + (L₁ * ‖μ₁ - μ₂‖) ^ 2 =
      (L₀ ^ 2 + L₁ ^ 2) * ‖μ₁ - μ₂‖ ^ 2 by ring,
      show ((L₀ + L₁ + (σ₁Sq + σ₂Sq)) * ‖μ₁ - μ₂‖) ^ 2 =
        (L₀ + L₁ + (σ₁Sq + σ₂Sq)) ^ 2 * ‖μ₁ - μ₂‖ ^ 2 by ring]
  have hrhs_nn : 0 ≤ (L₀ + L₁ + (σ₁Sq + σ₂Sq)) * ‖μ₁ - μ₂‖ :=
    mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂)]

/-- **Lemma 2(i) (`lemma_J_geometry`), quadratic descent upper bound**:
on `safeSet a b δ`, any Lipschitz constant `L_μ ≥ 0` for `policyGrad` yields
`𝓙_ρ(μ₂) - 𝓙_ρ(μ₁) ≤ ⟪∇_μ 𝓙_ρ(μ₁), μ₂ - μ₁⟫ + (L_μ / 2) * ‖μ₂ - μ₁‖^2`. -/
theorem expectedCost_sub_le_linear_add_quad {a b q r γ σ₁Sq σ₂Sq δ L_μ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hL0 : 0 ≤ L_μ)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_μ * ‖μ₁ - μ₂‖)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin 2)} (hμ₁ : μ₁ ∈ safeSet a b δ) (hμ₂ : μ₂ ∈ safeSet a b δ) :
    expectedCost a b q r γ ρ (twoGainPolicy μ₂) - expectedCost a b q r γ ρ (twoGainPolicy μ₁) ≤
      inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁) (μ₂ - μ₁) + (L_μ / 2) * ‖μ₂ - μ₁‖ ^ 2 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun μ' ↦ expectedCost a b q r γ ρ (twoGainPolicy μ')
  let d : EuclideanSpace ℝ (Fin 2) := μ₂ - μ₁
  let g₀ : ℝ := inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁) d
  let c₂ : ℝ := (L_μ / 2) * ‖d‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ -(F (μ₁ + t • d) - F μ₁ - t * g₀ - c₂ * t ^ 2)
  have hseg_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : μ₁ + t • d ∈ safeSet a b δ := by
    have heq : μ₁ + t • d = (1 - t) • μ₁ + t • μ₂ := by
      ext i
      simp [d, sub_smul, smul_sub]
      ring
    rw [heq]
    exact convex_safeSet a b δ hμ₁ hμ₂ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hψ_deriv {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      HasDerivAt ψ
        (-(inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d)) d - g₀ - 2 * c₂ * t)) t := by
    have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 (hseg_mem ht0 ht1)
    have hgrad := hasGradientAt_expectedCost (q := q) (r := r) hρ hγ0 ha.1 ha.2
    have hline : HasDerivAt (fun s : ℝ ↦ μ₁ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add μ₁
    have hF_line : HasDerivAt (fun s : ℝ ↦ F (μ₁ + s • d))
        (inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d)) d) t := by
      have hcomp := hgrad.hasFDerivAt.comp_hasDerivAt t hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin_term : HasDerivAt (fun s : ℝ ↦ s * g₀) g₀ t := by
      simpa using (hasDerivAt_id t).mul_const g₀
    have hquad_term : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (2 * c₂ * t) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h1 := hpow.const_mul c₂
      convert h1 using 1
      ring
    convert (((hF_line.sub (hasDerivAt_const t (F μ₁))).sub hlin_term).sub hquad_term).neg using 1
    ring
  have hψ_diff : DifferentiableOn ℝ ψ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hψ_deriv ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hψ_mono : MonotoneOn ψ (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hψ_diff.continuousOn
      (hψ_diff.mono interior_subset) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hψ_deriv ht.1.le ht.2.le).deriv]
    have hdiff_grad :
        inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d)) d - g₀ =
          inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d) -
            policyGrad a b q r γ σ₁Sq σ₂Sq μ₁) d := by
      dsimp [g₀]
      rw [inner_sub_left]
    have hcs :
        inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d) -
            policyGrad a b q r γ σ₁Sq σ₂Sq μ₁) d ≤
          ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d) -
            policyGrad a b q r γ σ₁Sq σ₂Sq μ₁‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_t :
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d) -
            policyGrad a b q r γ σ₁Sq σ₂Sq μ₁‖ ≤
          L_μ * (t * ‖d‖) := by
      have h1 := hLip (μ₁ + t • d) (hseg_mem ht.1.le ht.2.le) μ₁ hμ₁
      have hsub : (μ₁ + t • d) - μ₁ = t • d := add_sub_cancel_left μ₁ (t • d)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le] at h1
      exact h1
    have h2c2 : 2 * c₂ * t = L_μ * (t * ‖d‖) * ‖d‖ := by
      dsimp [c₂]
      ring
    have hbound :
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq (μ₁ + t • d) -
            policyGrad a b q r γ σ₁Sq σ₂Sq μ₁‖ * ‖d‖ ≤
          (L_μ * (t * ‖d‖)) * ‖d‖ :=
      mul_le_mul hlip_t le_rfl (norm_nonneg d)
        (mul_nonneg hL0 (mul_nonneg ht.1.le (norm_nonneg d)))
    linarith [hdiff_grad, hcs, hbound, h2c2]
  have hle := hψ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : ψ 0 = 0 := by simp [ψ]
  have h1 : ψ 1 = -(F μ₂ - F μ₁ - g₀ - c₂) := by
    simp [ψ, d, add_sub_cancel]
  rw [h0, h1] at hle
  change -(expectedCost a b q r γ ρ (twoGainPolicy μ₂) -
    expectedCost a b q r γ ρ (twoGainPolicy μ₁) -
    inner ℝ (policyGrad a b q r γ σ₁Sq σ₂Sq μ₁) (μ₂ - μ₁) -
    (L_μ / 2) * ‖μ₂ - μ₁‖ ^ 2) ≥ 0 at hle
  linarith

/-! ### Trajectory occupancy indicators and performance-difference series -/

private lemma measurable_stateValue_twoGainPolicy {a b q r γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    Measurable (stateValue a b q r γ (twoGainPolicy μ)) := by
  rw [show stateValue a b q r γ (twoGainPolicy μ) = fun x : ℝ ↦
      (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2 from
    funext (stateValue_twoGainPolicy hγ0 ha0 ha1)]
  exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
    (continuous_pow 2).measurable

private lemma integrable_stateValue_twoGainPolicy {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    Integrable (stateValue a b q r γ (twoGainPolicy μ)) ρ := by
  let C := max |valueCoeff1 a b q r γ μ| |valueCoeff2 a b q r γ μ|
  refine Integrable.mono' (hρ.integrable_sq.const_mul C)
    (measurable_stateValue_twoGainPolicy hγ0 ha0 ha1).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [stateValue_twoGainPolicy hγ0 ha0 ha1, Real.norm_eq_abs, abs_mul, abs_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Integrability and discounted summability of quadratic state-occupancy indicators along the
closed-loop trajectory generated by `twoGainPolicy μ`. -/
theorem occupancy_indicator_props {a b γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {x : ℝ | P x}) :
    (∀ t : ℕ, Integrable (fun x₀ : ℝ ↦
      if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ρ) ∧
    Summable (fun t : ℕ ↦ γ ^ t *
      ∫ x₀, (if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
        closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0) ∂ρ) := by
  set M := max |a + b * μ 0| |a + b * μ 1|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hγM2 : γ * M ^ 2 < 1 := by
    rcases le_max_iff.mp (le_rfl : M ≤ max |a + b * μ 0| |a + b * μ 1|) with hM | hM
    · rw [le_antisymm hM (le_max_left _ _), sq_abs]; exact ha0
    · rw [le_antisymm hM (le_max_right _ _), sq_abs]; exact ha1
  have hxt2 (t : ℕ) (x₀ : ℝ) :
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 ≤ (M ^ 2) ^ t * x₀ ^ 2 := by
    have hx := abs_closedLoopTraj_twoGainPolicy_le (a := a) (b := b) (μ := μ)
      (le_max_left _ _) (le_max_right _ _) x₀ t
    rw [← sq_abs (closedLoopTraj a b (twoGainPolicy μ) x₀ t), ← sq_abs x₀]
    calc
      |closedLoopTraj a b (twoGainPolicy μ) x₀ t| ^ 2 ≤ (M ^ t * |x₀|) ^ 2 := by gcongr
      _ = (M ^ 2) ^ t * |x₀| ^ 2 := by ring
  let ind : ℕ → ℝ → ℝ := fun t x₀ ↦
    if P (closedLoopTraj a b (twoGainPolicy μ) x₀ t) then
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 else 0
  have hint (t : ℕ) : Integrable (ind t) ρ := by
    have hm := measurable_closedLoopTraj_twoGainPolicy a b μ t
    refine Integrable.mono' (hρ.integrable_sq.const_mul ((M ^ 2) ^ t))
      ((Measurable.ite (hP.preimage hm) (hm.pow_const 2) measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x₀ ↦ ?_)
    dsimp [ind]; split_ifs
    · rw [abs_sq]; exact hxt2 t x₀
    · rw [abs_zero]; positivity
  refine ⟨hint, Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hγ0 t)
      (integral_nonneg fun x₀ ↦ by dsimp [ind]; split_ifs <;> positivity))
    (fun t ↦ ?_) ((summable_geometric_of_lt_one (by positivity) hγM2).mul_right (σ₁Sq + σ₂Sq))⟩
  have hle : (∫ x₀, ind t x₀ ∂ρ) ≤ (M ^ 2) ^ t * (σ₁Sq + σ₂Sq) := by
    calc
      (∫ x₀, ind t x₀ ∂ρ) ≤ ∫ x₀, (M ^ 2) ^ t * x₀ ^ 2 ∂ρ :=
        integral_mono (hint t) (hρ.integrable_sq.const_mul _) fun x₀ ↦ by
          dsimp [ind]; split_ifs
          · exact hxt2 t x₀
          · positivity
      _ = (M ^ 2) ^ t * (σ₁Sq + σ₂Sq) := by rw [integral_const_mul, hρ.integral_sq_eq]
  calc
    γ ^ t * (∫ x₀, ind t x₀ ∂ρ) ≤ γ ^ t * ((M ^ 2) ^ t * (σ₁Sq + σ₂Sq)) :=
      mul_le_mul_of_nonneg_left hle (pow_nonneg hγ0 t)
    _ = (γ * M ^ 2) ^ t * (σ₁Sq + σ₂Sq) := by rw [mul_pow]; ring

private lemma stageCost_twoGainPolicy_le (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    |q * x ^ 2 + r * twoGainPolicy μ x ^ 2| ≤
      (|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x ^ 2 := by
  rw [twoGainPolicy_def]
  calc
    |q * x ^ 2 + r * (if 0 ≤ x then μ 0 * x else μ 1 * x) ^ 2|
        ≤ |q * x ^ 2| + |r * (if 0 ≤ x then μ 0 * x else μ 1 * x) ^ 2| := abs_add_le _ _
    _ = |q| * x ^ 2 + |r| * (if 0 ≤ x then μ 0 * x else μ 1 * x) ^ 2 := by
          rw [abs_mul, abs_mul, abs_sq, abs_sq]
    _ ≤ |q| * x ^ 2 + |r| * (max (μ 0 ^ 2) (μ 1 ^ 2) * x ^ 2) := by
          gcongr
          split_ifs
          · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ = (|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x ^ 2 := by ring

/-- Performance-difference series for any two mean-square stabilizing two-gain policies `μ` and
`μ'`: `𝓙_ρ(μ) - 𝓙_ρ(μ')` equals the discounted trajectory sum of state-action advantage
`Q_{μ'}(x_t, π_μ(x_t)) - J_{μ'}(x_t)`. -/
theorem expectedCost_sub_eq_tsum_stateActionValue {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ μ' : EuclideanSpace ℝ (Fin 2)}
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    (hb0 : γ * (a + b * μ' 0) ^ 2 < 1) (hb1 : γ * (a + b * μ' 1) ^ 2 < 1) :
    expectedCost a b q r γ ρ (twoGainPolicy μ) - expectedCost a b q r γ ρ (twoGainPolicy μ') =
      ∑' t : ℕ, γ ^ t *
        ∫ x₀, (stateActionValue a b q r γ μ'
            (closedLoopTraj a b (twoGainPolicy μ) x₀ t)
            (twoGainPolicy μ (closedLoopTraj a b (twoGainPolicy μ) x₀ t)) -
          stateValue a b q r γ (twoGainPolicy μ')
            (closedLoopTraj a b (twoGainPolicy μ) x₀ t)) ∂ρ := by
  set M := max |a + b * μ 0| |a + b * μ 1|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hγM2 : γ * M ^ 2 < 1 := by
    rcases le_max_iff.mp (le_rfl : M ≤ max |a + b * μ 0| |a + b * μ 1|) with hM | hM
    · rw [le_antisymm hM (le_max_left _ _), sq_abs]; exact ha0
    · rw [le_antisymm hM (le_max_right _ _), sq_abs]; exact ha1
  set C' := max |valueCoeff1 a b q r γ μ'| |valueCoeff2 a b q r γ μ'|
  have hC'0 : 0 ≤ C' := le_max_of_le_left (abs_nonneg _)
  let K0 : ℝ := |q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2) + 2 * C'
  have hK0 : 0 ≤ K0 := by positivity
  let f : ℕ → ℝ → ℝ := fun t x₀ ↦
    γ ^ t * (stateActionValue a b q r γ μ'
        (closedLoopTraj a b (twoGainPolicy μ) x₀ t)
        (twoGainPolicy μ (closedLoopTraj a b (twoGainPolicy μ) x₀ t)) -
      stateValue a b q r γ (twoGainPolicy μ')
        (closedLoopTraj a b (twoGainPolicy μ) x₀ t))
  let bound : ℕ → ℝ → ℝ := fun t x₀ ↦ (γ * M ^ 2) ^ t * (K0 * x₀ ^ 2)
  have hxt2 (t : ℕ) (x₀ : ℝ) :
      closedLoopTraj a b (twoGainPolicy μ) x₀ t ^ 2 ≤ (M ^ 2) ^ t * x₀ ^ 2 := by
    have hx := abs_closedLoopTraj_twoGainPolicy_le (a := a) (b := b) (μ := μ)
      (le_max_left _ _) (le_max_right _ _) x₀ t
    rw [← sq_abs (closedLoopTraj a b (twoGainPolicy μ) x₀ t), ← sq_abs x₀]
    calc
      |closedLoopTraj a b (twoGainPolicy μ) x₀ t| ^ 2 ≤ (M ^ t * |x₀|) ^ 2 := by gcongr
      _ = (M ^ 2) ^ t * |x₀| ^ 2 := by ring
  have hJ'_le (z : ℝ) : |stateValue a b q r γ (twoGainPolicy μ') z| ≤ C' * z ^ 2 := by
    rw [stateValue_twoGainPolicy hγ0 hb0 hb1 z, abs_mul, abs_sq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg z)
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hbound_f (t : ℕ) (x₀ : ℝ) : ‖f t x₀‖ ≤ bound t x₀ := by
    dsimp [f, bound]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    set x := closedLoopTraj a b (twoGainPolicy μ) x₀ t
    have hstep_sq : (a * x + b * twoGainPolicy μ x) ^ 2 ≤ M ^ 2 * x ^ 2 := by
      have h1 : |a * x + b * twoGainPolicy μ x| ≤ M * |x| := by
        simpa [closedLoopNext_def] using
          abs_closedLoopNext_twoGainPolicy_le (a := a) (b := b) (μ := μ)
            (le_max_left _ _) (le_max_right _ _) x
      rw [← sq_abs (a * x + b * twoGainPolicy μ x), ← sq_abs x]
      calc
        |a * x + b * twoGainPolicy μ x| ^ 2 ≤ (M * |x|) ^ 2 := by gcongr
        _ = M ^ 2 * |x| ^ 2 := by ring
    have hdiff_le :
        |stateActionValue a b q r γ μ' x (twoGainPolicy μ x) -
          stateValue a b q r γ (twoGainPolicy μ') x| ≤ K0 * x ^ 2 := by
      rw [stateActionValue_def]
      have hJnext :
          |γ * stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x)| ≤
            1 * (C' * x ^ 2) := by
        rw [abs_mul, abs_of_nonneg hγ0]
        calc
          γ * |stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x)|
              ≤ γ * (C' * (a * x + b * twoGainPolicy μ x) ^ 2) :=
                mul_le_mul_of_nonneg_left (hJ'_le _) hγ0
          _ ≤ γ * (C' * (M ^ 2 * x ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_sq hC'0) hγ0
          _ = (γ * M ^ 2) * (C' * x ^ 2) := by ring
          _ ≤ 1 * (C' * x ^ 2) :=
                mul_le_mul_of_nonneg_right hγM2.le (mul_nonneg hC'0 (sq_nonneg x))
      have htri : |q * x ^ 2 + r * twoGainPolicy μ x ^ 2 +
          γ * stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x) -
          stateValue a b q r γ (twoGainPolicy μ') x| ≤
          |q * x ^ 2 + r * twoGainPolicy μ x ^ 2| +
          |γ * stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x)| +
          |stateValue a b q r γ (twoGainPolicy μ') x| := by
        have h1 := abs_sub
          (q * x ^ 2 + r * twoGainPolicy μ x ^ 2 +
            γ * stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x))
          (stateValue a b q r γ (twoGainPolicy μ') x)
        have h2 := abs_add_le (q * x ^ 2 + r * twoGainPolicy μ x ^ 2)
          (γ * stateValue a b q r γ (twoGainPolicy μ') (a * x + b * twoGainPolicy μ x))
        linarith
      have hsc := stageCost_twoGainPolicy_le q r μ x
      have hJx := hJ'_le x
      dsimp [K0]
      linarith
    calc
      γ ^ t * |stateActionValue a b q r γ μ' x (twoGainPolicy μ x) -
          stateValue a b q r γ (twoGainPolicy μ') x|
          ≤ γ ^ t * (K0 * x ^ 2) := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hγ0 t)
      _ ≤ γ ^ t * (K0 * ((M ^ 2) ^ t * x₀ ^ 2)) := by gcongr; exact hxt2 t x₀
      _ = (γ * M ^ 2) ^ t * (K0 * x₀ ^ 2) := by rw [mul_pow]; ring
  have hpoint_hasSum (x₀ : ℝ) :
      HasSum (fun t : ℕ ↦ f t x₀)
        (stateValue a b q r γ (twoGainPolicy μ) x₀ -
          stateValue a b q r γ (twoGainPolicy μ') x₀) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · let x : ℕ → ℝ := fun t ↦ closedLoopTraj a b (twoGainPolicy μ) x₀ t
      let c : ℕ → ℝ := fun t ↦ q * x t ^ 2 + r * twoGainPolicy μ (x t) ^ 2
      have htel : ∀ N : ℕ, (∑ t ∈ Finset.range N, f t x₀) =
          (∑ t ∈ Finset.range N, γ ^ t * c t) +
            γ ^ N * stateValue a b q r γ (twoGainPolicy μ') (x N) -
            stateValue a b q r γ (twoGainPolicy μ') x₀ := by
        intro N
        induction N with
        | zero => simp [x]
        | succ N ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have hxsucc : a * x N + b * twoGainPolicy μ (x N) = x (N + 1) :=
            (closedLoopTraj_succ a b (twoGainPolicy μ) x₀ N).symm
          dsimp [f]
          rw [stateActionValue_def]
          change (∑ t ∈ Finset.range N, γ ^ t * c t) +
              γ ^ N * stateValue a b q r γ (twoGainPolicy μ') (x N) -
              stateValue a b q r γ (twoGainPolicy μ') x₀ +
              γ ^ N * (c N + γ * stateValue a b q r γ (twoGainPolicy μ')
                (a * x N + b * twoGainPolicy μ (x N)) -
                stateValue a b q r γ (twoGainPolicy μ') (x N)) =
            (∑ t ∈ Finset.range N, γ ^ t * c t) + γ ^ N * c N +
              γ ^ (N + 1) * stateValue a b q r γ (twoGainPolicy μ') (x (N + 1)) -
              stateValue a b q r γ (twoGainPolicy μ') x₀
          rw [hxsucc, pow_succ']; ring
      have hJ_summ : Summable (fun t : ℕ ↦ γ ^ t * c t) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (by positivity) hγM2).mul_right
            ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x₀ ^ 2)) fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
        have hk_nn : 0 ≤ |q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2) := by positivity
        calc
          γ ^ t * |c t| ≤ γ ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * (x t) ^ 2) :=
            mul_le_mul_of_nonneg_left (stageCost_twoGainPolicy_le q r μ (x t)) (pow_nonneg hγ0 t)
          _ ≤ γ ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * ((M ^ 2) ^ t * x₀ ^ 2)) := by
            gcongr; exact hxt2 t x₀
          _ = (γ * M ^ 2) ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x₀ ^ 2) := by
            rw [mul_pow]; ring
      have hJ_lim : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, γ ^ t * c t) atTop
          (nhds (stateValue a b q r γ (twoGainPolicy μ) x₀)) := by
        rw [stateValue_def]; exact hJ_summ.hasSum.tendsto_sum_nat
      have hrem_bound : ∀ N : ℕ, ‖γ ^ N * stateValue a b q r γ (twoGainPolicy μ') (x N)‖ ≤
          (γ * M ^ 2) ^ N * (C' * x₀ ^ 2) := fun N ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
        calc
          γ ^ N * |stateValue a b q r γ (twoGainPolicy μ') (x N)|
              ≤ γ ^ N * (C' * (x N) ^ 2) := mul_le_mul_of_nonneg_left (hJ'_le _) (pow_nonneg hγ0 N)
          _ ≤ γ ^ N * (C' * ((M ^ 2) ^ N * x₀ ^ 2)) := by gcongr; exact hxt2 N x₀
          _ = (γ * M ^ 2) ^ N * (C' * x₀ ^ 2) := by rw [mul_pow]; ring
      have hrem_lim : Tendsto (fun N : ℕ ↦ γ ^ N * stateValue a b q r γ (twoGainPolicy μ') (x N))
          atTop (nhds 0) := by
        have hgeo : Tendsto (fun N : ℕ ↦ (γ * M ^ 2) ^ N * (C' * x₀ ^ 2)) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hγM2).mul_const _
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) hrem_bound hgeo)
      have htot := (hJ_lim.add hrem_lim).sub
        (tendsto_const_nhds (x := stateValue a b q r γ (twoGainPolicy μ') x₀))
      rw [add_zero] at htot
      exact htot.congr (fun N ↦ (htel N).symm)
    · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ hbound_f t x₀)
        ((summable_geometric_of_lt_one (by positivity) hγM2).mul_right (K0 * x₀ ^ 2))
  have hmeas (t : ℕ) : AEStronglyMeasurable (f t) ρ := by
    have hm_traj := measurable_closedLoopTraj_twoGainPolicy a b μ t
    have hm_act := (measurable_twoGainPolicy μ).comp hm_traj
    have hm_Q :=
      (contDiff_stateActionValue (q := q) (r := r) hγ0 hb0 hb1).continuous.measurable.comp
        (hm_traj.prodMk hm_act)
    have hm_J :=
      (measurable_stateValue_twoGainPolicy (q := q) (r := r) hγ0 hb0 hb1).comp hm_traj
    exact (measurable_const.mul (hm_Q.sub hm_J)).aestronglyMeasurable
  have hdom_int : Integrable (fun x₀ : ℝ ↦ ∑' t : ℕ, bound t x₀) ρ := by
    rw [show (fun x₀ : ℝ ↦ ∑' t : ℕ, bound t x₀) = fun x₀ : ℝ ↦ (K0 / (1 - γ * M ^ 2)) * x₀ ^ 2 from
      funext fun x₀ ↦ by
        dsimp [bound]; rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hγM2]; ring]
    exact hρ.integrable_sq.const_mul _
  have htsum := (hasSum_integral_of_dominated_convergence bound hmeas
    (fun t ↦ Eventually.of_forall (hbound_f t))
    (Eventually.of_forall fun x₀ ↦
      (summable_geometric_of_lt_one (by positivity) hγM2).mul_right (K0 * x₀ ^ 2))
    hdom_int (Eventually.of_forall hpoint_hasSum)).tsum_eq
  rw [expectedCost_def, expectedCost_def,
    ← integral_sub (integrable_stateValue_twoGainPolicy hρ hγ0 ha0 ha1)
      (integrable_stateValue_twoGainPolicy hρ hγ0 hb0 hb1)]
  simpa [f, integral_const_mul] using htsum.symm

end Papers.arxiv_2604_22138
