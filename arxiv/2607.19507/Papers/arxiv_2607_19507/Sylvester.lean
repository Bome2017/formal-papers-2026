module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heike Faßbender, Serkan Gugercin, Till
   Peters, "Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality
   Conditions for Model Reduction, and Algorithmic Solutions", arXiv:2607.19507v1,
   https://arxiv.org/abs/2607.19507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_19507.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Generalized Bilinear Sylvester Equations, Gramians, and Error-System Lyapunov Equations

Contraction-mapping solvability, positive semidefiniteness, and block uniqueness results for the
generalized bilinear Lyapunov and Sylvester equations of Section 3 of `arXiv:2607.19507`
(*Bilinear Systems with Quadratic Outputs: $\mathcal{H}_2$ Analysis, Optimality Conditions for
Model Reduction, and Algorithmic Solutions* by Heike Faßbender, Serkan Gugercin, and Till Peters).

## Main declarations

* `biquadSylvOp`, `biquadSylvBase`, `biquadContractionRate`,
  `isUnit_biquadSylvOp_of_contraction`, `isUnit_biquadSylvOp_of_bounds`, `biquadSylvSolve`,
  `existsUnique_biquadSylv_of_isUnit`, `isSymm_biquadSylvSolve_of_isUnit`,
  `posSemidef_biquadSylvSolve_of_bounds`: generalized multiterm bilinear Sylvester operator and
  Banach contraction solver.
* `reachGramian`, `obsLyapSol`, `crossReachGramian`, `crossObsSylvSol`: canonical solutions to the
  BQO generalized Lyapunov and cross-Sylvester equations.
* `existsUnique_reachGramian_and_obsLyapSol`, `existsUnique_sylv_E_F`, `existsUnique_err_lyap`,
  `reachGramian_err`, `obsLyapSol_err`: formalizations of the generalized Lyapunov and Sylvester
  uniqueness theorems and block error-system formulas in Section 3.

## Source correspondence

* Section 3 (`\label{sec:3}`):
  - `\label{thm:PQ}` and `\label{thm:PQhat}`: `reachGramian`, `obsLyapSol`,
    `existsUnique_reachGramian_and_obsLyapSol`.
  - `\label{thm:SylvEq}`: `crossReachGramian`, `crossObsSylvSol`, `existsUnique_sylv_E_F`.
  - `\label{cor:err_Lyap}`: `existsUnique_err_lyap`, `reachGramian_err`, `obsLyapSol_err`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_19507

open Filter MeasureTheory Topology
open scoped Kronecker Matrix

/-! ### 1. Generalized Bilinear Sylvester / Lyapunov Equations via Contraction Mapping -/

section BilinearSylvester

open scoped Matrix.Norms.L2Operator

/-- Generalized bilinear Sylvester linear operator
`X ↦ A * X + X * Bᵀ + ∑ k, G k * X * (H k)ᵀ` on `Matrix n r ℝ`. -/
def biquadSylvOp {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ) :
    Matrix n r ℝ →ₗ[ℝ] Matrix n r ℝ :=
  mulLeftLinearMap r ℝ A + mulRightLinearMap n ℝ Bᵀ +
    ∑ k : m, (mulLeftLinearMap r ℝ (G k)).comp (mulRightLinearMap n ℝ (H k)ᵀ)

theorem biquadSylvOp_def {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ) :
    biquadSylvOp A B G H =
      mulLeftLinearMap r ℝ A + mulRightLinearMap n ℝ Bᵀ +
        ∑ k : m, (mulLeftLinearMap r ℝ (G k)).comp (mulRightLinearMap n ℝ (H k)ᵀ) :=
  rfl

@[simp, grind =]
theorem biquadSylvOp_apply {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ)
    (X : Matrix n r ℝ) :
    biquadSylvOp A B G H X = A * X + X * Bᵀ + ∑ k : m, G k * X * (H k)ᵀ := by
  simp [biquadSylvOp_def, Matrix.mul_assoc]

/-- Base Sylvester integral `-L_{A, B}⁻¹ R = ∫₀^∞ exp (t • A) * R * exp (t • Bᵀ) dt`. -/
def biquadSylvBase {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (R : Matrix n r ℝ) : Matrix n r ℝ :=
  ∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Bᵀ)

theorem biquadSylvBase_def {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (R : Matrix n r ℝ) :
    biquadSylvBase A B R = ∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Bᵀ) := rfl

private lemma continuous_expMat_mul_expMat_transpose {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (R : Matrix n r ℝ) (B : Matrix r r ℝ) :
    Continuous fun t : ℝ ↦ expMat (t • A) * R * expMat (t • Bᵀ) :=
  ((continuous_expMat_smul A).matrix_mul continuous_const).matrix_mul
    (continuous_expMat_smul Bᵀ)

theorem integrableOn_expMat_mul_expMat_transpose {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) (R : Matrix n r ℝ) :
    IntegrableOn (fun t : ℝ ↦ expMat (t • A) * R * expMat (t • Bᵀ)) (Set.Ici (0 : ℝ)) := by
  have hcont := continuous_expMat_mul_expMat_transpose A R B
  have hB' := IsExpDecay.transpose hB
  have hsum : 0 < α + αhat := add_pos hA.alpha_pos hB.alpha_pos
  have hdom_ioi : IntegrableOn
      (fun t : ℝ ↦ (β * βhat * l2OpNorm R) * Real.exp (-(α + αhat) * t)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(α + αhat)) (by linarith) 0).const_mul _
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (β * βhat * l2OpNorm R) * Real.exp (-(α + αhat) * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hdom_ioi
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hexp : Real.exp (-α * t) * Real.exp (-αhat * t) = Real.exp (-(α + αhat) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ β * Real.exp (-α * t) * l2OpNorm R :=
    mul_nonneg (mul_nonneg hA.beta_pos.le (Real.exp_nonneg _)) (l2OpNorm_nonneg R)
  calc ‖expMat (t • A) * R * expMat (t • Bᵀ)‖
      ≤ l2OpNorm (expMat (t • A) * R) * l2OpNorm (expMat (t • Bᵀ)) := l2OpNorm_mul_le _ _
    _ ≤ (l2OpNorm (expMat (t • A)) * l2OpNorm R) * l2OpNorm (expMat (t • Bᵀ)) :=
        mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
    _ ≤ ((β * Real.exp (-α * t)) * l2OpNorm R) * (βhat * Real.exp (-αhat * t)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hA.bound ht) (l2OpNorm_nonneg R))
          (hB'.bound ht) (l2OpNorm_nonneg _) hnn
    _ = (β * βhat * l2OpNorm R) * Real.exp (-(α + αhat) * t) := by rw [← hexp]; ring

theorem l2OpNorm_biquadSylvBase_le {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) (R : Matrix n r ℝ) :
    l2OpNorm (biquadSylvBase A B R) ≤ (β * βhat / (α + αhat)) * l2OpNorm R := by
  have hB' := IsExpDecay.transpose hB
  have hsum : 0 < α + αhat := add_pos hA.alpha_pos hB.alpha_pos
  have hint_exp : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α + αhat) * t)) = (α + αhat)⁻¹ := by
    rw [integral_exp_mul_Ioi (a := -(α + αhat)) (by linarith) (0 : ℝ)]
    simp only [mul_zero, Real.exp_zero, neg_add_rev]
    rw [show -1 / (-αhat + -α) = (α + αhat)⁻¹ by
      field_simp [hsum.ne', (show -αhat + -α ≠ 0 by linarith)]; ring]
  have hnorm_le : l2OpNorm (biquadSylvBase A B R) ≤
      ∫ t in Set.Ici (0 : ℝ), (β * βhat * l2OpNorm R) * Real.exp (-(α + αhat) * t) := by
    rw [l2OpNorm_def, biquadSylvBase_def]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (a := -(α + αhat)) (by linarith) 0).const_mul _)
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hexp : Real.exp (-α * t) * Real.exp (-αhat * t) = Real.exp (-(α + αhat) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnn : 0 ≤ β * Real.exp (-α * t) * l2OpNorm R :=
        mul_nonneg (mul_nonneg hA.beta_pos.le (Real.exp_nonneg _)) (l2OpNorm_nonneg R)
      calc ‖expMat (t • A) * R * expMat (t • Bᵀ)‖
          ≤ l2OpNorm (expMat (t • A) * R) * l2OpNorm (expMat (t • Bᵀ)) := l2OpNorm_mul_le _ _
        _ ≤ (l2OpNorm (expMat (t • A)) * l2OpNorm R) * l2OpNorm (expMat (t • Bᵀ)) :=
            mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
        _ ≤ ((β * Real.exp (-α * t)) * l2OpNorm R) * (βhat * Real.exp (-αhat * t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hA.bound ht) (l2OpNorm_nonneg R))
              (hB'.bound ht) (l2OpNorm_nonneg _) hnn
        _ = (β * βhat * l2OpNorm R) * Real.exp (-(α + αhat) * t) := by rw [← hexp]; ring
  refine hnorm_le.trans_eq ?_
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, hint_exp]
  ring

theorem mul_biquadSylvBase_add_mul_transpose {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) (R : Matrix n r ℝ) :
    A * biquadSylvBase A B R + biquadSylvBase A B R * Bᵀ = -R := by
  let L : Matrix n r ℝ →L[ℝ] Matrix n r ℝ :=
    (mulLeftLinearMap r ℝ A + mulRightLinearMap n ℝ Bᵀ).toContinuousLinearMap
  have hcont_f : Continuous fun t : ℝ ↦ expMat (t • A) * R * expMat (t • Bᵀ) :=
    continuous_expMat_mul_expMat_transpose A R B
  have hint_ici := integrableOn_expMat_mul_expMat_transpose hA hB R
  have hint_ioi := (integrableOn_Ici_iff_integrableOn_Ioi).mp hint_ici
  have hlim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, expMat (t • A) * R * expMat (t • Bᵀ))
      atTop (𝓝 (biquadSylvBase A B R)) := by
    rw [biquadSylvBase_def, integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id
  have hlhs : Tendsto (fun T : ℝ ↦
      L (∫ t in (0 : ℝ)..T, expMat (t • A) * R * expMat (t • Bᵀ)))
      atTop (𝓝 (L (biquadSylvBase A B R))) := L.continuous.continuousAt.tendsto.comp hlim
  have hrhs_eq : ∀ T : ℝ, L (∫ t in (0 : ℝ)..T, expMat (t • A) * R * expMat (t • Bᵀ)) =
      expMat (T • A) * R * expMat (T • Bᵀ) - R := fun T ↦ by
    have hcomm := L.intervalIntegral_comp_comm (μ := volume) (hcont_f.intervalIntegrable 0 T)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun τ : ℝ ↦ expMat (τ • A) * R * expMat (τ • Bᵀ))
          (L (expMat (s • A) * R * expMat (s • Bᵀ))) s := fun s _ ↦ by
      simpa [L] using hasDerivAt_expMat_smul_mul_expMat_smul_transpose A R B s
    have hint_d : IntervalIntegrable
        (fun s : ℝ ↦ L (expMat (s • A) * R * expMat (s • Bᵀ))) volume 0 T :=
      (L.continuous.comp hcont_f).intervalIntegrable 0 T
    rw [← hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_d]
    simp
  have hprod_lim : Tendsto (fun T : ℝ ↦ expMat (T • A) * R * expMat (T • Bᵀ))
      atTop (𝓝 0) := by
    have hmulc : Continuous (fun p : Matrix n n ℝ × Matrix r r ℝ ↦ p.1 * R * p.2) :=
      (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
    simpa [Function.comp_def, Matrix.zero_mul, Matrix.mul_zero] using
      (hmulc.tendsto (0, 0)).comp (hA.tendsto_expMat_zero.prodMk_nhds
        (IsExpDecay.transpose hB).tendsto_expMat_zero)
  have hrhs_lim : Tendsto (fun T : ℝ ↦ expMat (T • A) * R * expMat (T • Bᵀ) - R)
      atTop (𝓝 (-R)) := by
    simpa [zero_sub] using hprod_lim.sub tendsto_const_nhds
  rw [show (fun T : ℝ ↦ L (∫ t in (0 : ℝ)..T, expMat (t • A) * R * expMat (t • Bᵀ))) =
      fun T : ℝ ↦ expMat (T • A) * R * expMat (T • Bᵀ) - R from funext hrhs_eq] at hlhs
  simpa [L] using tendsto_nhds_unique hlhs hrhs_lim

theorem eq_zero_of_mul_add_mul_transpose_eq_zero {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) {X : Matrix n r ℝ}
    (hX : A * X + X * Bᵀ = 0) : X = 0 := by
  let f : ℝ → Matrix n r ℝ := fun t ↦ expMat (t • A) * X * expMat (t • Bᵀ)
  have hf_const : ∀ t : ℝ, f t = f 0 := by
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
      have hd := hasDerivAt_expMat_smul_mul_expMat_smul_transpose' A X B s
      rwa [hX, Matrix.mul_zero, Matrix.zero_mul] at hd
    exact fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hmulc : Continuous (fun p : Matrix n n ℝ × Matrix r r ℝ ↦ p.1 * X * p.2) :=
      (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
    simpa [f, Function.comp_def, Matrix.zero_mul, Matrix.mul_zero] using
      (hmulc.tendsto (0, 0)).comp (hA.tendsto_expMat_zero.prodMk_nhds
        (IsExpDecay.transpose hB).tendsto_expMat_zero)
  have hlim' : Tendsto (fun _ : ℝ ↦ X) atTop (𝓝 0) :=
    hlim.congr fun t ↦ by rw [hf_const t]; simp [f]
  exact tendsto_const_nhds_iff.mp hlim'

theorem eq_biquadSylvBase_of_eq {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) {X R : Matrix n r ℝ}
    (hX : A * X + X * Bᵀ + R = 0) : X = biquadSylvBase A B R := by
  refine sub_eq_zero.mp (eq_zero_of_mul_add_mul_transpose_eq_zero hA hB ?_)
  have h1 : A * X + X * Bᵀ = -R := eq_neg_of_add_eq_zero_left hX
  have h2 := mul_biquadSylvBase_add_mul_transpose hA hB R
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, h1, h2, sub_self]

theorem biquadSylvBase_add {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat) (R₁ R₂ : Matrix n r ℝ) :
    biquadSylvBase A B (R₁ + R₂) = biquadSylvBase A B R₁ + biquadSylvBase A B R₂ := by
  symm
  refine eq_biquadSylvBase_of_eq hA hB ?_
  have h1 := mul_biquadSylvBase_add_mul_transpose hA hB R₁
  have h2 := mul_biquadSylvBase_add_mul_transpose hA hB R₂
  rw [Matrix.mul_add, Matrix.add_mul]
  calc A * biquadSylvBase A B R₁ + A * biquadSylvBase A B R₂ +
        (biquadSylvBase A B R₁ * Bᵀ + biquadSylvBase A B R₂ * Bᵀ) + (R₁ + R₂)
      = (A * biquadSylvBase A B R₁ + biquadSylvBase A B R₁ * Bᵀ + R₁) +
          (A * biquadSylvBase A B R₂ + biquadSylvBase A B R₂ * Bᵀ + R₂) := by abel
    _ = (-R₁ + R₁) + (-R₂ + R₂) := by rw [h1, h2]
    _ = 0 := by simp

theorem biquadSylvBase_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n ℝ} {α β : ℝ} (hA : IsExpDecay A α β) (hR : R.IsSymm) :
    (biquadSylvBase A A R).IsSymm := by
  rw [Matrix.IsSymm]
  refine eq_biquadSylvBase_of_eq hA hA ?_
  have h := congrArg Matrix.transpose (mul_biquadSylvBase_add_mul_transpose hA hA R)
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_neg, hR.eq, add_comm] at h
  rw [h, neg_add_cancel]

theorem biquadSylvBase_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n ℝ} (hR : R.PosSemidef) :
    (biquadSylvBase A A R).PosSemidef := by
  rw [biquadSylvBase_def]
  by_cases hint : IntegrableOn (fun t : ℝ ↦ expMat (t • A) * R * expMat (t • Aᵀ)) (Set.Ici (0 : ℝ))
  · let qform : (n → ℝ) → (Matrix n n ℝ →L[ℝ] ℝ) := fun v ↦
      { toFun := fun M ↦ v ⬝ᵥ M *ᵥ v
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := Continuous.dotProduct continuous_const
          (continuous_id.matrix_mulVec continuous_const) }
    let tCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap
    have hsymm : (∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Aᵀ)).IsSymm := by
      have hc : (∫ t in Set.Ici (0 : ℝ), tCLM (expMat (t • A) * R * expMat (t • Aᵀ))) =
          tCLM (∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Aᵀ)) :=
        tCLM.integral_comp_comm hint
      change tCLM (∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Aᵀ)) = _
      rw [← hc]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      change (expMat (t • A) * R * expMat (t • Aᵀ))ᵀ = _
      have hRs : Rᵀ = R := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, expMat_transpose, Matrix.transpose_smul,
        Matrix.transpose_transpose, expMat_transpose, Matrix.transpose_smul, hRs,
        ← Matrix.mul_assoc]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hsymm.eq, fun v ↦ ?_⟩
    rw [star_trivial]
    have hc : (∫ t in Set.Ici (0 : ℝ), qform v (expMat (t • A) * R * expMat (t • Aᵀ))) =
        qform v (∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Aᵀ)) :=
      (qform v).integral_comp_comm hint
    change 0 ≤ qform v (∫ t in Set.Ici (0 : ℝ), expMat (t • A) * R * expMat (t • Aᵀ))
    rw [← hc]
    refine setIntegral_nonneg measurableSet_Ici fun t _ ↦ ?_
    change 0 ≤ v ⬝ᵥ ((expMat (t • A) * R * expMat (t • Aᵀ)) *ᵥ v)
    have hexp : expMat (t • Aᵀ) = (expMat (t • A))ᵀ := by
      rw [← Matrix.transpose_smul, ← expMat_transpose]
    rw [hexp]
    have hpsd := hR.mul_mul_conjTranspose_same (expMat (t • A))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hpsd.dotProduct_mulVec_nonneg v
  · rw [integral_undef hint]; exact Matrix.PosSemidef.zero

/-- Contraction rate `(β * β̂ / (α + α̂)) * gNorm * hNorm`. -/
def biquadContractionRate (α β αhat βhat gNorm hNorm : ℝ) : ℝ :=
  (β * βhat / (α + αhat)) * gNorm * hNorm

theorem biquadContractionRate_def (α β αhat βhat gNorm hNorm : ℝ) :
    biquadContractionRate α β αhat βhat gNorm hNorm =
      (β * βhat / (α + αhat)) * gNorm * hNorm := rfl

theorem biquadContractionRate_nonneg {α β αhat βhat gNorm hNorm : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαhat : 0 < αhat) (hβhat : 0 < βhat)
    (hg : 0 ≤ gNorm) (hh : 0 ≤ hNorm) :
    0 ≤ biquadContractionRate α β αhat βhat gNorm hNorm := by
  dsimp [biquadContractionRate]; positivity

theorem biquadContractionRate_lt_one {α β αhat βhat gNorm hNorm : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαhat : 0 < αhat) (hβhat : 0 < βhat)
    (_hg0 : 0 ≤ gNorm) (hh0 : 0 ≤ hNorm)
    (hg : gNorm ^ 2 < 2 * α / β ^ 2) (hh : hNorm ^ 2 < 2 * αhat / βhat ^ 2) :
    biquadContractionRate α β αhat βhat gNorm hNorm < 1 := by
  dsimp [biquadContractionRate]
  have hsum : 0 < α + αhat := add_pos hα hαhat
  have hg1 : gNorm < Real.sqrt (2 * α) / β := by
    rw [lt_div_iff₀ hβ]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [mul_pow]
    exact (lt_div_iff₀ (sq_pos_of_pos hβ)).mp hg
  have hh1 : hNorm < Real.sqrt (2 * αhat) / βhat := by
    rw [lt_div_iff₀ hβhat]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [mul_pow]
    exact (lt_div_iff₀ (sq_pos_of_pos hβhat)).mp hh
  have hprod : gNorm * hNorm < (Real.sqrt (2 * α) / β) * (Real.sqrt (2 * αhat) / βhat) := by
    have h1 : gNorm * hNorm ≤ (Real.sqrt (2 * α) / β) * hNorm :=
      mul_le_mul_of_nonneg_right hg1.le hh0
    have h2 : (Real.sqrt (2 * α) / β) * hNorm <
        (Real.sqrt (2 * α) / β) * (Real.sqrt (2 * αhat) / βhat) :=
      mul_lt_mul_of_pos_left hh1 (by positivity)
    exact h1.trans_lt h2
  have h1 : (β * βhat / (α + αhat)) * (gNorm * hNorm) <
      (β * βhat / (α + αhat)) * ((Real.sqrt (2 * α) / β) * (Real.sqrt (2 * αhat) / βhat)) :=
    mul_lt_mul_of_pos_left hprod (by positivity)
  have hamgm : 2 * Real.sqrt α * Real.sqrt αhat ≤ α + αhat := by
    nlinarith [sq_nonneg (Real.sqrt α - Real.sqrt αhat),
      Real.sq_sqrt hα.le, Real.sq_sqrt hαhat.le]
  have h2 : (β * βhat / (α + αhat)) * ((Real.sqrt (2 * α) / β) * (Real.sqrt (2 * αhat) / βhat)) =
      (2 * Real.sqrt α * Real.sqrt αhat) / (α + αhat) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    field_simp [hβ.ne', hβhat.ne', hsum.ne']
    rw [Real.sq_sqrt (by positivity)]
  have h3 : (2 * Real.sqrt α * Real.sqrt αhat) / (α + αhat) ≤ 1 := (div_le_one hsum).mpr hamgm
  linarith

private lemma contraction_fixedPoint_biquad {n m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat)
    (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ)
    (hc : biquadContractionRate α β αhat βhat
      (l2OpNorm (Matrix.of fun i (kj : m × n) ↦ G kj.1 i kj.2))
      (l2OpNorm (Matrix.of fun i (kj : m × r) ↦ H kj.1 i kj.2)) < 1)
    (E : Matrix n r ℝ) :
    ∃! X : Matrix n r ℝ, biquadSylvOp A B G H X + E = 0 := by
  let Gmat : Matrix n (m × n) ℝ := Matrix.of fun i kj ↦ G kj.1 i kj.2
  let Hmat : Matrix r (m × r) ℝ := Matrix.of fun i kj ↦ H kj.1 i kj.2
  let c : ℝ := biquadContractionRate α β αhat βhat (l2OpNorm Gmat) (l2OpNorm Hmat)
  have hc_nn : 0 ≤ c := biquadContractionRate_nonneg hA.alpha_pos hA.beta_pos
    hB.alpha_pos hB.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _)
  let cnn : NNReal := ⟨c, hc_nn⟩
  have hcnn : cnn < 1 := hc
  let opPi : Matrix n r ℝ → Matrix n r ℝ := fun X ↦ ∑ k : m, G k * X * (H k)ᵀ
  have hPi_eq : ∀ X : Matrix n r ℝ, opPi X = Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X) * Hmatᵀ :=
    fun X ↦ by
      have hH : (Matrix.of fun (ki : m × r) j ↦ (H ki.1)ᵀ ki.2 j) = Hmatᵀ := by
        ext ⟨k, i⟩ j; rfl
      rw [← hH]; exact (mul_one_kronecker_mul G X (fun k ↦ (H k)ᵀ)).symm
  have hPi_norm : ∀ X : Matrix n r ℝ,
      l2OpNorm (opPi X) ≤ l2OpNorm Gmat * l2OpNorm Hmat * l2OpNorm X := fun X ↦ by
    rw [hPi_eq X]
    calc l2OpNorm (Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X) * Hmatᵀ)
        ≤ l2OpNorm (Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X)) * l2OpNorm Hmatᵀ := l2OpNorm_mul_le _ _
      _ ≤ (l2OpNorm Gmat * l2OpNorm ((1 : Matrix m m ℝ) ⊗ₖ X)) * l2OpNorm Hmat := by
          rw [l2OpNorm_transpose]
          exact mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
      _ ≤ (l2OpNorm Gmat * l2OpNorm X) * l2OpNorm Hmat := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2OpNorm_one_kronecker_le X) (l2OpNorm_nonneg _))
            (l2OpNorm_nonneg _)
      _ = l2OpNorm Gmat * l2OpNorm Hmat * l2OpNorm X := by ring
  let T : Matrix n r ℝ → Matrix n r ℝ := fun X ↦ biquadSylvBase A B (E + opPi X)
  have hT_sub : ∀ X Y : Matrix n r ℝ, T X - T Y = biquadSylvBase A B (opPi (X - Y)) :=
    fun X Y ↦ by
      have hadd : E + opPi X = (E + opPi Y) + opPi (X - Y) := by
        simp only [opPi, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]; abel
      dsimp only [T]
      rw [hadd, biquadSylvBase_add hA hB (E + opPi Y) (opPi (X - Y)), add_sub_cancel_left]
  have hcontr : ContractingWith cnn T := by
    refine ⟨hcnn, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← l2OpNorm_def, ← l2OpNorm_def, hT_sub X Y]
    have hα := hA.alpha_pos; have hβ := hA.beta_pos
    have hαhat := hB.alpha_pos; have hβhat := hB.beta_pos
    calc l2OpNorm (biquadSylvBase A B (opPi (X - Y)))
        ≤ (β * βhat / (α + αhat)) * l2OpNorm (opPi (X - Y)) :=
          l2OpNorm_biquadSylvBase_le hA hB _
      _ ≤ (β * βhat / (α + αhat)) * (l2OpNorm Gmat * l2OpNorm Hmat * l2OpNorm (X - Y)) :=
          mul_le_mul_of_nonneg_left (hPi_norm (X - Y)) (by positivity)
      _ = (cnn : ℝ) * l2OpNorm (X - Y) := by
          change _ = c * l2OpNorm (X - Y)
          dsimp only [c, biquadContractionRate]; ring
  have hiff : ∀ X : Matrix n r ℝ, T X = X ↔ biquadSylvOp A B G H X + E = 0 := fun X ↦ by
    constructor
    · intro hTX
      have hL := mul_biquadSylvBase_add_mul_transpose hA hB (E + opPi X)
      dsimp only [T] at hTX
      rw [hTX] at hL
      rw [biquadSylvOp_apply]
      calc A * X + X * Bᵀ + ∑ k : m, G k * X * (H k)ᵀ + E
          = (A * X + X * Bᵀ) + (E + opPi X) := by dsimp [opPi]; abel
        _ = -(E + opPi X) + (E + opPi X) := by rw [hL]
        _ = 0 := neg_add_cancel _
    · intro hX
      rw [biquadSylvOp_apply] at hX
      symm
      refine eq_biquadSylvBase_of_eq hA hB ?_
      simpa [opPi, add_assoc, add_left_comm, add_comm] using hX
  exact ⟨hcontr.fixedPoint T, (hiff _).mp hcontr.fixedPoint_isFixedPt,
    fun Y hY ↦ hcontr.fixedPoint_unique ((hiff Y).mpr hY)⟩

theorem isUnit_biquadSylvOp_of_contraction {n m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat)
    (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ)
    (hc : biquadContractionRate α β αhat βhat
      (l2OpNorm (Matrix.of fun i (kj : m × n) ↦ G kj.1 i kj.2))
      (l2OpNorm (Matrix.of fun i (kj : m × r) ↦ H kj.1 i kj.2)) < 1) :
    IsUnit (biquadSylvOp A B G H) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro X₁ X₂ hX
  have h0 : biquadSylvOp A B G H (X₁ - X₂) + 0 = 0 := by
    rw [map_sub, hX, sub_self, add_zero]
  have h0' : biquadSylvOp A B G H (0 : Matrix n r ℝ) + 0 = 0 := by simp
  have hu := (contraction_fixedPoint_biquad hA hB G H hc 0).unique h0 h0'
  exact sub_eq_zero.mp hu

theorem isUnit_biquadSylvOp_of_bounds {n m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {α β αhat βhat : ℝ}
    (hA : IsExpDecay A α β) (hB : IsExpDecay B αhat βhat)
    {G : m → Matrix n n ℝ} {H : m → Matrix r r ℝ}
    (hG : l2OpNorm (Matrix.of fun i (kj : m × n) ↦ G kj.1 i kj.2) ^ 2 < 2 * α / β ^ 2)
    (hH : l2OpNorm (Matrix.of fun i (kj : m × r) ↦ H kj.1 i kj.2) ^ 2 < 2 * αhat / βhat ^ 2) :
    IsUnit (biquadSylvOp A B G H) :=
  isUnit_biquadSylvOp_of_contraction hA hB G H
    (biquadContractionRate_lt_one hA.alpha_pos hA.beta_pos hB.alpha_pos hB.beta_pos
      (l2OpNorm_nonneg _) (l2OpNorm_nonneg _) hG hH)

/-- Algebraic solver for `A * X + X * Bᵀ + ∑ k, G k * X * (H k)ᵀ + E = 0`, returning
`-Ring.inverse (biquadSylvOp A B G H) E`. -/
def biquadSylvSolve {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ)
    (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ) (E : Matrix n r ℝ) : Matrix n r ℝ :=
  -Ring.inverse (biquadSylvOp A B G H) E

theorem biquadSylvSolve_def {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ)
    (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ) (E : Matrix n r ℝ) :
    biquadSylvSolve A B G H E = -Ring.inverse (biquadSylvOp A B G H) E := rfl

@[simp, grind =]
theorem biquadSylvSolve_zero {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ) :
    biquadSylvSolve A B G H 0 = 0 := by simp [biquadSylvSolve_def]

theorem biquadSylvSolve_neg {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix r r ℝ) (G : m → Matrix n n ℝ) (H : m → Matrix r r ℝ)
    (E : Matrix n r ℝ) :
    biquadSylvSolve A B G H (-E) = -biquadSylvSolve A B G H E := by
  simp [biquadSylvSolve_def]

theorem biquadSylvOp_biquadSylvSolve_of_isUnit {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {G : m → Matrix n n ℝ} {H : m → Matrix r r ℝ}
    (hu : IsUnit (biquadSylvOp A B G H)) (E : Matrix n r ℝ) :
    biquadSylvOp A B G H (biquadSylvSolve A B G H E) + E = 0 := by
  rw [biquadSylvSolve_def, map_neg]
  have h := LinearMap.congr_fun (Ring.mul_inverse_cancel (biquadSylvOp A B G H) hu) E
  have h' : biquadSylvOp A B G H (Ring.inverse (biquadSylvOp A B G H) E) = E := by
    simpa [Module.End.mul_eq_comp] using h
  rw [h', neg_add_cancel]

theorem biquadSylvSolve_eq_of_eq_of_isUnit {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {G : m → Matrix n n ℝ} {H : m → Matrix r r ℝ}
    (hu : IsUnit (biquadSylvOp A B G H)) {X E : Matrix n r ℝ}
    (hX : biquadSylvOp A B G H X + E = 0) :
    biquadSylvSolve A B G H E = X := by
  have hinv := LinearMap.congr_fun (Ring.inverse_mul_cancel (biquadSylvOp A B G H) hu) X
  have hE : E = -(biquadSylvOp A B G H X) := eq_neg_of_add_eq_zero_right hX
  rw [hE, biquadSylvSolve_neg, biquadSylvSolve_def, neg_neg]
  simpa [Module.End.mul_eq_comp] using hinv

theorem existsUnique_biquadSylv_of_isUnit {n m r : Type*} [Fintype n] [Fintype m] [Fintype r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {G : m → Matrix n n ℝ} {H : m → Matrix r r ℝ}
    (hu : IsUnit (biquadSylvOp A B G H)) (E : Matrix n r ℝ) :
    ∃! X : Matrix n r ℝ, A * X + X * Bᵀ + ∑ k : m, G k * X * (H k)ᵀ + E = 0 :=
  ⟨biquadSylvSolve A B G H E,
    by simpa [biquadSylvOp_apply] using biquadSylvOp_biquadSylvSolve_of_isUnit hu E,
    fun X hX ↦
      (biquadSylvSolve_eq_of_eq_of_isUnit hu (by simpa [biquadSylvOp_apply] using hX)).symm⟩

theorem isSymm_biquadSylvSolve_of_isUnit {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {G : m → Matrix n n ℝ}
    (hu : IsUnit (biquadSylvOp A A G G)) {E : Matrix n n ℝ} (hE : E.IsSymm) :
    (biquadSylvSolve A A G G E).IsSymm := by
  rw [Matrix.IsSymm]
  symm
  refine biquadSylvSolve_eq_of_eq_of_isUnit hu ?_
  have h := congrArg Matrix.transpose (biquadSylvOp_biquadSylvSolve_of_isUnit hu E)
  rw [biquadSylvOp_apply, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
    Matrix.transpose_zero, hE.eq] at h
  have hsum : (∑ k : m, (G k * biquadSylvSolve A A G G E * (G k)ᵀ)ᵀ) =
      ∑ k : m, G k * (biquadSylvSolve A A G G E)ᵀ * (G k)ᵀ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hsum] at h
  rw [biquadSylvOp_apply]
  calc A * (biquadSylvSolve A A G G E)ᵀ + (biquadSylvSolve A A G G E)ᵀ * Aᵀ +
        ∑ k : m, G k * (biquadSylvSolve A A G G E)ᵀ * (G k)ᵀ + E
      = (biquadSylvSolve A A G G E)ᵀ * Aᵀ + A * (biquadSylvSolve A A G G E)ᵀ +
          ∑ k : m, G k * (biquadSylvSolve A A G G E)ᵀ * (G k)ᵀ + E := by abel
    _ = 0 := h

theorem posSemidef_biquadSylvSolve_of_bounds {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {α β : ℝ} (hA : IsExpDecay A α β) (G : m → Matrix n n ℝ)
    (hG : l2OpNorm (Matrix.of fun i (kj : m × n) ↦ G kj.1 i kj.2) ^ 2 < 2 * α / β ^ 2)
    {E : Matrix n n ℝ} (hE : E.PosSemidef) :
    (biquadSylvSolve A A G G E).PosSemidef := by
  let Gmat : Matrix n (m × n) ℝ := Matrix.of fun i kj ↦ G kj.1 i kj.2
  let c : ℝ := biquadContractionRate α β α β (l2OpNorm Gmat) (l2OpNorm Gmat)
  have hc : c < 1 := biquadContractionRate_lt_one hA.alpha_pos hA.beta_pos hA.alpha_pos
    hA.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _) hG hG
  have hc_nn : 0 ≤ c := biquadContractionRate_nonneg hA.alpha_pos hA.beta_pos hA.alpha_pos
    hA.beta_pos (l2OpNorm_nonneg _) (l2OpNorm_nonneg _)
  let opPi : Matrix n n ℝ → Matrix n n ℝ := fun X ↦ ∑ k : m, G k * X * (G k)ᵀ
  let T : Matrix n n ℝ → Matrix n n ℝ := fun X ↦ biquadSylvBase A A (E + opPi X)
  have hPi_eq : ∀ X : Matrix n n ℝ, opPi X = Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X) * Gmatᵀ :=
    fun X ↦ by
      have hH : (Matrix.of fun (ki : m × n) j ↦ (G ki.1)ᵀ ki.2 j) = Gmatᵀ := by
        ext ⟨k, i⟩ j; rfl
      rw [← hH]; exact (mul_one_kronecker_mul G X (fun k ↦ (G k)ᵀ)).symm
  have hPi_norm : ∀ X : Matrix n n ℝ,
      l2OpNorm (opPi X) ≤ l2OpNorm Gmat * l2OpNorm Gmat * l2OpNorm X := fun X ↦ by
    rw [hPi_eq X]
    calc l2OpNorm (Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X) * Gmatᵀ)
        ≤ l2OpNorm (Gmat * ((1 : Matrix m m ℝ) ⊗ₖ X)) * l2OpNorm Gmatᵀ := l2OpNorm_mul_le _ _
      _ ≤ (l2OpNorm Gmat * l2OpNorm ((1 : Matrix m m ℝ) ⊗ₖ X)) * l2OpNorm Gmat := by
          rw [l2OpNorm_transpose]
          exact mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
      _ ≤ (l2OpNorm Gmat * l2OpNorm X) * l2OpNorm Gmat := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2OpNorm_one_kronecker_le X) (l2OpNorm_nonneg _))
            (l2OpNorm_nonneg _)
      _ = l2OpNorm Gmat * l2OpNorm Gmat * l2OpNorm X := by ring
  have hT_sub : ∀ X Y : Matrix n n ℝ, T X - T Y = biquadSylvBase A A (opPi (X - Y)) :=
    fun X Y ↦ by
      have hadd : E + opPi X = (E + opPi Y) + opPi (X - Y) := by
        simp only [opPi, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]; abel
      dsimp only [T]
      rw [hadd, biquadSylvBase_add hA hA (E + opPi Y) (opPi (X - Y)), add_sub_cancel_left]
  let cnn : NNReal := ⟨c, hc_nn⟩
  have hcontr : ContractingWith cnn T := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← l2OpNorm_def, ← l2OpNorm_def, hT_sub X Y]
    have hα := hA.alpha_pos; have hβ := hA.beta_pos
    calc l2OpNorm (biquadSylvBase A A (opPi (X - Y)))
        ≤ (β * β / (α + α)) * l2OpNorm (opPi (X - Y)) := l2OpNorm_biquadSylvBase_le hA hA _
      _ ≤ (β * β / (α + α)) * (l2OpNorm Gmat * l2OpNorm Gmat * l2OpNorm (X - Y)) :=
          mul_le_mul_of_nonneg_left (hPi_norm (X - Y)) (by positivity)
      _ = (cnn : ℝ) * l2OpNorm (X - Y) := by
          change _ = c * l2OpNorm (X - Y)
          dsimp only [c, biquadContractionRate]; ring
  have hT_psd : ∀ {X : Matrix n n ℝ}, X.PosSemidef → (T X).PosSemidef := fun hX ↦ by
    refine biquadSylvBase_posSemidef (hE.add (Matrix.posSemidef_sum _ fun k _ ↦ ?_))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same (G k)
  have hiter_psd : ∀ k : ℕ, ((T^[k]) 0).PosSemidef := by
    intro k
    induction k with
    | zero => exact Matrix.PosSemidef.zero
    | succ k ih => simpa only [Function.iterate_succ', Function.comp_apply] using hT_psd ih
  have htend : Tendsto (fun k : ℕ ↦ (T^[k]) 0) atTop (𝓝 (hcontr.fixedPoint T)) :=
    hcontr.tendsto_iterate_fixedPoint 0
  have hfix_psd : (hcontr.fixedPoint T).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      have hij : Tendsto (fun k : ℕ ↦ (T^[k]) 0 j i) atTop
          (𝓝 (hcontr.fixedPoint T j i)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend j) i
      have hji : Tendsto (fun k : ℕ ↦ (T^[k]) 0 i j) atTop
          (𝓝 (hcontr.fixedPoint T i j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j
      have heq : ∀ k : ℕ, (T^[k]) 0 j i = (T^[k]) 0 i j := fun k ↦ by
        have hs : ((T^[k]) 0)ᵀ = (T^[k]) 0 := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hiter_psd k).isHermitian.eq
        simpa [Matrix.transpose_apply] using congrFun (congrFun hs i) j
      exact tendsto_nhds_unique hij (hji.congr fun k ↦ (heq k).symm)
    · rw [star_trivial]
      have hq : Continuous fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
        Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
      exact ge_of_tendsto (hq.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun k ↦ by
          simpa using (hiter_psd k).dotProduct_mulVec_nonneg v)
  have hu : IsUnit (biquadSylvOp A A G G) := isUnit_biquadSylvOp_of_bounds hA hA hG hG
  have heq : biquadSylvSolve A A G G E = hcontr.fixedPoint T := by
    refine biquadSylvSolve_eq_of_eq_of_isUnit hu ?_
    have hL := mul_biquadSylvBase_add_mul_transpose hA hA (E + opPi (hcontr.fixedPoint T))
    have hfix : T (hcontr.fixedPoint T) = hcontr.fixedPoint T := hcontr.fixedPoint_isFixedPt
    change biquadSylvBase A A (E + opPi (hcontr.fixedPoint T)) = hcontr.fixedPoint T at hfix
    rw [hfix] at hL
    rw [biquadSylvOp_apply]
    calc A * hcontr.fixedPoint T + hcontr.fixedPoint T * Aᵀ +
          ∑ k : m, G k * hcontr.fixedPoint T * (G k)ᵀ + E
        = (A * hcontr.fixedPoint T + hcontr.fixedPoint T * Aᵀ) +
            (E + opPi (hcontr.fixedPoint T)) := by
            dsimp [opPi]; abel
      _ = -(E + opPi (hcontr.fixedPoint T)) + (E + opPi (hcontr.fixedPoint T)) := by rw [hL]
      _ = 0 := neg_add_cancel _
  rwa [heq]

end BilinearSylvester

/-! ### 2. BQO Gramians, Mixed Sylvester Solutions, and Theorems of Section 3 -/

section Section3Theorems

open scoped Matrix.Norms.L2Operator

/-- Reachability Gramian `P` solving `\eqref{eq:Pfull}` for a BQO realization `S`. -/
def reachGramian {n m p : Type*} [Fintype n] [Fintype m] (S : BqoRealization n m p) :
    Matrix n n ℝ :=
  biquadSylvSolve S.A S.A S.N S.N (S.B * S.Bᵀ)

theorem reachGramian_def {n m p : Type*} [Fintype n] [Fintype m] (S : BqoRealization n m p) :
    reachGramian S = biquadSylvSolve S.A S.A S.N S.N (S.B * S.Bᵀ) := rfl

/-- Dual Lyapunov solution `Q` solving `\eqref{eq:Qfull}` for a BQO realization `S`. -/
def obsLyapSol {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] (S : BqoRealization n m p) :
    Matrix n n ℝ :=
  biquadSylvSolve S.Aᵀ S.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (S.N k)ᵀ)
    (∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C)

theorem obsLyapSol_def {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) :
    obsLyapSol S = biquadSylvSolve S.Aᵀ S.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (S.N k)ᵀ)
      (∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C) := rfl

/-- Cross-Gramian `X` solving `\eqref{eq:P_mix}` for `(S, Ŝ)`. -/
def crossReachGramian {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) : Matrix n r ℝ :=
  biquadSylvSolve S.A Shat.A S.N Shat.N (S.B * Shat.Bᵀ)

theorem crossReachGramian_def {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    crossReachGramian S Shat = biquadSylvSolve S.A Shat.A S.N Shat.N (S.B * Shat.Bᵀ) := rfl

/-- Dual cross-Sylvester solution `Y` solving `\eqref{eq:Q_mix}` for `(S, Ŝ)`. -/
def crossObsSylvSol {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) : Matrix n r ℝ :=
  biquadSylvSolve S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
    (-(∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C))

theorem crossObsSylvSol_def {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p) :
    crossObsSylvSol S Shat =
      biquadSylvSolve S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)
        (-(∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C)) := rfl

theorem reachGramian_eq {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {S : BqoRealization n m p} {α β : ℝ} (hA : IsExpDecay S.A α β)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    S.A * reachGramian S + reachGramian S * S.Aᵀ +
        ∑ k : m, S.N k * reachGramian S * (S.N k)ᵀ + S.B * S.Bᵀ = 0 := by
  have hu := isUnit_biquadSylvOp_of_bounds hA hA hN hN
  simpa [reachGramian_def, biquadSylvOp_apply] using
    biquadSylvOp_biquadSylvSolve_of_isUnit hu (S.B * S.Bᵀ)

theorem posSemidef_reachGramian {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    (reachGramian S).PosSemidef := by
  refine posSemidef_biquadSylvSolve_of_bounds hA S.N hN ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose S.B

theorem isSymm_reachGramian {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) :
    (reachGramian S).IsSymm :=
  (posSemidef_reachGramian hA hN).isHermitian

private lemma isUnit_dualBiquadSylvOp_of_bounds {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    IsUnit (biquadSylvOp S.Aᵀ Shat.Aᵀ (fun k ↦ (S.N k)ᵀ) (fun k ↦ (Shat.N k)ᵀ)) := by
  have hNT' : l2OpNorm (Matrix.of fun i (kj : m × n) ↦ (S.N kj.1)ᵀ i kj.2) ^ 2 < 2 * α / β ^ 2 :=
    by simpa [BqoRealization.NTmat_def] using hNT
  have hNThat' : l2OpNorm (Matrix.of fun i (kj : m × r) ↦ (Shat.N kj.1)ᵀ i kj.2) ^ 2 <
      2 * αhat / βhat ^ 2 := by
    simpa [BqoRealization.NTmat_def] using hNThat
  exact isUnit_biquadSylvOp_of_bounds (IsExpDecay.transpose hA) (IsExpDecay.transpose hAhat)
    hNT' hNThat'

theorem obsLyapSol_eq {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] {S : BqoRealization n m p} {α β : ℝ} (hA : IsExpDecay S.A α β)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    S.Aᵀ * obsLyapSol S + obsLyapSol S * S.A +
        ∑ k : m, (S.N k)ᵀ * obsLyapSol S * S.N k +
        ∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C = 0 := by
  have hu := isUnit_dualBiquadSylvOp_of_bounds hA hA hNT hNT
  have heq := biquadSylvOp_biquadSylvSolve_of_isUnit hu
    (∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C)
  simpa [obsLyapSol_def, biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using heq

theorem posSemidef_obsLyapSol {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    (obsLyapSol S).PosSemidef := by
  have hNT' : l2OpNorm (Matrix.of fun i (kj : m × n) ↦ (S.N kj.1)ᵀ i kj.2) ^ 2 < 2 * α / β ^ 2 :=
    by simpa [BqoRealization.NTmat_def] using hNT
  refine posSemidef_biquadSylvSolve_of_bounds (IsExpDecay.transpose hA) (fun k ↦ (S.N k)ᵀ) hNT' ?_
  refine (Matrix.posSemidef_sum _ fun j _ ↦ ?_).add ?_
  · have hP := posSemidef_reachGramian hA hN
    have hMj := (hM j).eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hMj] using
      hP.mul_mul_conjTranspose_same (S.M j)
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self S.C

theorem isSymm_obsLyapSol {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] {S : BqoRealization n m p} {α β : ℝ}
    (hA : IsExpDecay S.A α β) (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2) (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    (obsLyapSol S).IsSymm :=
  (posSemidef_obsLyapSol hA hM hN hNT).isHermitian

/-- Unique symmetric positive semidefinite solutions `P, Q` to `\eqref{eq:PQ_full}`. -/
theorem existsUnique_reachGramian_and_obsLyapSol {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {S : BqoRealization n m p} {α β : ℝ} (hA : IsExpDecay S.A α β)
    (hM : ∀ j, (S.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2) :
    (reachGramian S).PosSemidef ∧
    (obsLyapSol S).PosSemidef ∧
    (∃! P : Matrix n n ℝ,
      S.A * P + P * S.Aᵀ + ∑ k : m, S.N k * P * (S.N k)ᵀ + S.B * S.Bᵀ = 0) ∧
    (∃! Q : Matrix n n ℝ,
      S.Aᵀ * Q + Q * S.A + ∑ k : m, (S.N k)ᵀ * Q * S.N k +
        ∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C = 0) := by
  have huP := isUnit_biquadSylvOp_of_bounds hA hA hN hN
  have huQ := isUnit_dualBiquadSylvOp_of_bounds hA hA hNT hNT
  refine ⟨posSemidef_reachGramian hA hN, posSemidef_obsLyapSol hA hM hN hNT, ?_, ?_⟩
  · exact existsUnique_biquadSylv_of_isUnit huP (S.B * S.Bᵀ)
  · simpa [Matrix.transpose_transpose, add_assoc] using
      existsUnique_biquadSylv_of_isUnit huQ
        (∑ j : p, S.M j * reachGramian S * S.M j + S.Cᵀ * S.C)

theorem crossReachGramian_eq {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    S.A * crossReachGramian S Shat + crossReachGramian S Shat * Shat.Aᵀ +
        ∑ k : m, S.N k * crossReachGramian S Shat * (Shat.N k)ᵀ + S.B * Shat.Bᵀ = 0 := by
  have hu := isUnit_biquadSylvOp_of_bounds hA hAhat hN hNhat
  simpa [crossReachGramian_def, biquadSylvOp_apply] using
    biquadSylvOp_biquadSylvSolve_of_isUnit hu (S.B * Shat.Bᵀ)

theorem crossObsSylvSol_eq {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    [Fintype p] {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    S.Aᵀ * crossObsSylvSol S Shat + crossObsSylvSol S Shat * Shat.A +
        ∑ k : m, (S.N k)ᵀ * crossObsSylvSol S Shat * Shat.N k -
        ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j - S.Cᵀ * Shat.C = 0 := by
  have hu := isUnit_dualBiquadSylvOp_of_bounds hA hAhat hNT hNThat
  have heq := biquadSylvOp_biquadSylvSolve_of_isUnit hu
    (-(∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C))
  simp only [biquadSylvOp_apply, Matrix.transpose_transpose] at heq
  rw [← crossObsSylvSol_def] at heq
  calc S.Aᵀ * crossObsSylvSol S Shat + crossObsSylvSol S Shat * Shat.A +
        ∑ k : m, (S.N k)ᵀ * crossObsSylvSol S Shat * Shat.N k -
        ∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j - S.Cᵀ * Shat.C
      = S.Aᵀ * crossObsSylvSol S Shat + crossObsSylvSol S Shat * Shat.A +
          ∑ k : m, (S.N k)ᵀ * crossObsSylvSol S Shat * Shat.N k +
          (-(∑ j : p, S.M j * crossReachGramian S Shat * Shat.M j + S.Cᵀ * Shat.C)) := by abel
    _ = 0 := heq

/-- Unique solvability of the general Sylvester equations `\eqref{eq:sylvE}` and `\eqref{eq:sylvF}`.
-/
theorem existsUnique_sylv_E_F {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2)
    (E F : Matrix n r ℝ) :
    (∃! X : Matrix n r ℝ,
      S.A * X + X * Shat.Aᵀ + ∑ k : m, S.N k * X * (Shat.N k)ᵀ + E = 0) ∧
    (∃! Y : Matrix n r ℝ,
      S.Aᵀ * Y + Y * Shat.A + ∑ k : m, (S.N k)ᵀ * Y * Shat.N k + F = 0) := by
  have huE := isUnit_biquadSylvOp_of_bounds hA hAhat hN hNhat
  have huF := isUnit_dualBiquadSylvOp_of_bounds hA hAhat hNT hNThat
  exact ⟨existsUnique_biquadSylv_of_isUnit huE E,
    by simpa [Matrix.transpose_transpose] using existsUnique_biquadSylv_of_isUnit huF F⟩

/-- Self-dual symmetry for `crossReachGramian S S = reachGramian S` and
`crossObsSylvSol S S = -obsLyapSol S`. -/
theorem crossReachGramian_self {n m p : Type*} [Fintype n] [Fintype m]
    (S : BqoRealization n m p) : crossReachGramian S S = reachGramian S := rfl

theorem crossObsSylvSol_self {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (S : BqoRealization n m p) : crossObsSylvSol S S = -obsLyapSol S := by
  rw [crossObsSylvSol_def, obsLyapSol_def, biquadSylvSolve_neg, crossReachGramian_self]

private lemma fromBlocks_diag_mul_fromBlocks {n r : Type*} [Fintype n] [Fintype r]
    (D₁ : Matrix n n ℝ) (D₂ : Matrix r r ℝ)
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ) (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ) :
    Matrix.fromBlocks D₁ 0 0 D₂ * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ =
      Matrix.fromBlocks (D₁ * P₁₁) (D₁ * P₁₂) (D₂ * P₂₁) (D₂ * P₂₂) := by
  simp [Matrix.fromBlocks_multiply]

private lemma fromBlocks_mul_fromBlocks_diag {n r : Type*} [Fintype n] [Fintype r]
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ) (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ)
    (D₁ : Matrix n n ℝ) (D₂ : Matrix r r ℝ) :
    Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ * Matrix.fromBlocks D₁ 0 0 D₂ =
      Matrix.fromBlocks (P₁₁ * D₁) (P₁₂ * D₂) (P₂₁ * D₁) (P₂₂ * D₂) := by
  simp [Matrix.fromBlocks_multiply]

private lemma sum_fromBlocks_eq {n r α : Type*} [Fintype α]
    (f₁₁ : α → Matrix n n ℝ) (f₁₂ : α → Matrix n r ℝ)
    (f₂₁ : α → Matrix r n ℝ) (f₂₂ : α → Matrix r r ℝ) :
    (∑ a : α, Matrix.fromBlocks (f₁₁ a) (f₁₂ a) (f₂₁ a) (f₂₂ a)) =
      Matrix.fromBlocks (∑ a : α, f₁₁ a) (∑ a : α, f₁₂ a)
        (∑ a : α, f₂₁ a) (∑ a : α, f₂₂ a) := by
  ext i j; cases i <;> cases j <;> simp [Matrix.sum_apply]

private lemma err_P_hom_eq_iff {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ)
    (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ) :
    (S.err Shat).A * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ +
        Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ * (S.err Shat).Aᵀ +
        ∑ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
          ((S.err Shat).N k)ᵀ = 0 ↔
      (S.A * P₁₁ + P₁₁ * S.Aᵀ + ∑ k : m, S.N k * P₁₁ * (S.N k)ᵀ = 0) ∧
      (S.A * P₁₂ + P₁₂ * Shat.Aᵀ + ∑ k : m, S.N k * P₁₂ * (Shat.N k)ᵀ = 0) ∧
      (Shat.A * P₂₁ + P₂₁ * S.Aᵀ + ∑ k : m, Shat.N k * P₂₁ * (S.N k)ᵀ = 0) ∧
      (Shat.A * P₂₂ + P₂₂ * Shat.Aᵀ + ∑ k : m, Shat.N k * P₂₂ * (Shat.N k)ᵀ = 0) := by
  have hNsum : (∑ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
      ((S.err Shat).N k)ᵀ) =
      Matrix.fromBlocks (∑ k : m, S.N k * P₁₁ * (S.N k)ᵀ)
        (∑ k : m, S.N k * P₁₂ * (Shat.N k)ᵀ)
        (∑ k : m, Shat.N k * P₂₁ * (S.N k)ᵀ)
        (∑ k : m, Shat.N k * P₂₂ * (Shat.N k)ᵀ) := by
    have hterm : ∀ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
        ((S.err Shat).N k)ᵀ =
        Matrix.fromBlocks (S.N k * P₁₁ * (S.N k)ᵀ) (S.N k * P₁₂ * (Shat.N k)ᵀ)
          (Shat.N k * P₂₁ * (S.N k)ᵀ) (Shat.N k * P₂₂ * (Shat.N k)ᵀ) := fun k ↦ by
      rw [BqoRealization.err_N, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_zero]
      rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag]
    simp_rw [hterm, sum_fromBlocks_eq]
  rw [BqoRealization.err_A, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag, hNsum,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rw [h₁₁, h₁₂, h₂₁, h₂₂]
    ext i j; cases i <;> cases j <;> rfl

private lemma err_Q_hom_eq_iff {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (Q₁₁ : Matrix n n ℝ) (Q₁₂ : Matrix n r ℝ)
    (Q₂₁ : Matrix r n ℝ) (Q₂₂ : Matrix r r ℝ) :
    (S.err Shat).Aᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ +
        Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (S.err Shat).A +
        ∑ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
          (S.err Shat).N k = 0 ↔
      (S.Aᵀ * Q₁₁ + Q₁₁ * S.A + ∑ k : m, (S.N k)ᵀ * Q₁₁ * S.N k = 0) ∧
      (S.Aᵀ * Q₁₂ + Q₁₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Q₁₂ * Shat.N k = 0) ∧
      (Shat.Aᵀ * Q₂₁ + Q₂₁ * S.A + ∑ k : m, (Shat.N k)ᵀ * Q₂₁ * S.N k = 0) ∧
      (Shat.Aᵀ * Q₂₂ + Q₂₂ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Q₂₂ * Shat.N k = 0) := by
  have hNsum : (∑ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
      (S.err Shat).N k) =
      Matrix.fromBlocks (∑ k : m, (S.N k)ᵀ * Q₁₁ * S.N k)
        (∑ k : m, (S.N k)ᵀ * Q₁₂ * Shat.N k)
        (∑ k : m, (Shat.N k)ᵀ * Q₂₁ * S.N k)
        (∑ k : m, (Shat.N k)ᵀ * Q₂₂ * Shat.N k) := by
    have hterm : ∀ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
        (S.err Shat).N k =
        Matrix.fromBlocks ((S.N k)ᵀ * Q₁₁ * S.N k) ((S.N k)ᵀ * Q₁₂ * Shat.N k)
          ((Shat.N k)ᵀ * Q₂₁ * S.N k) ((Shat.N k)ᵀ * Q₂₂ * Shat.N k) := fun k ↦ by
      rw [BqoRealization.err_N, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_zero]
      rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag]
    simp_rw [hterm, sum_fromBlocks_eq]
  rw [BqoRealization.err_A, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag, hNsum,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rw [h₁₁, h₁₂, h₂₁, h₂₂]
    ext i j; cases i <;> cases j <;> rfl

private lemma err_P_eq_iff {n m p r : Type*} [Fintype n] [Fintype m] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ)
    (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ) :
    (S.err Shat).A * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ +
        Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ * (S.err Shat).Aᵀ +
        ∑ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
          ((S.err Shat).N k)ᵀ +
        (S.err Shat).B * (S.err Shat).Bᵀ = 0 ↔
      (S.A * P₁₁ + P₁₁ * S.Aᵀ + ∑ k : m, S.N k * P₁₁ * (S.N k)ᵀ + S.B * S.Bᵀ = 0) ∧
      (S.A * P₁₂ + P₁₂ * Shat.Aᵀ + ∑ k : m, S.N k * P₁₂ * (Shat.N k)ᵀ + S.B * Shat.Bᵀ = 0) ∧
      (Shat.A * P₂₁ + P₂₁ * S.Aᵀ + ∑ k : m, Shat.N k * P₂₁ * (S.N k)ᵀ + Shat.B * S.Bᵀ = 0) ∧
      (Shat.A * P₂₂ + P₂₂ * Shat.Aᵀ + ∑ k : m, Shat.N k * P₂₂ * (Shat.N k)ᵀ +
        Shat.B * Shat.Bᵀ = 0) := by
  have hNsum : (∑ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
      ((S.err Shat).N k)ᵀ) =
      Matrix.fromBlocks (∑ k : m, S.N k * P₁₁ * (S.N k)ᵀ)
        (∑ k : m, S.N k * P₁₂ * (Shat.N k)ᵀ)
        (∑ k : m, Shat.N k * P₂₁ * (S.N k)ᵀ)
        (∑ k : m, Shat.N k * P₂₂ * (Shat.N k)ᵀ) := by
    have hterm : ∀ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
        ((S.err Shat).N k)ᵀ =
        Matrix.fromBlocks (S.N k * P₁₁ * (S.N k)ᵀ) (S.N k * P₁₂ * (Shat.N k)ᵀ)
          (Shat.N k * P₂₁ * (S.N k)ᵀ) (Shat.N k * P₂₂ * (Shat.N k)ᵀ) := fun k ↦ by
      rw [BqoRealization.err_N, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_zero]
      rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag]
    simp_rw [hterm, sum_fromBlocks_eq]
  have hBB : (S.err Shat).B * (S.err Shat).Bᵀ =
      Matrix.fromBlocks (S.B * S.Bᵀ) (S.B * Shat.Bᵀ) (Shat.B * S.Bᵀ) (Shat.B * Shat.Bᵀ) :=
    stackRows_mul_transpose S.B Shat.B S.B Shat.B
  rw [BqoRealization.err_A, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag, hNsum, hBB,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) h
    · ext i j; simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    rw [h₁₁, h₁₂, h₂₁, h₂₂]
    ext i j; cases i <;> cases j <;> rfl

private lemma err_Q_eq_iff {n m p r : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    (S : BqoRealization n m p) (Shat : BqoRealization r m p)
    (P : Matrix n n ℝ) (X : Matrix n r ℝ) (Phat : Matrix r r ℝ)
    (Q₁₁ : Matrix n n ℝ) (Q₁₂ : Matrix n r ℝ)
    (Q₂₁ : Matrix r n ℝ) (Q₂₂ : Matrix r r ℝ) :
    (S.err Shat).Aᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ +
        Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (S.err Shat).A +
        ∑ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
          (S.err Shat).N k +
        ∑ j : p, (S.err Shat).M j * Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).M j +
        (S.err Shat).Cᵀ * (S.err Shat).C = 0 ↔
      (S.Aᵀ * Q₁₁ + Q₁₁ * S.A + ∑ k : m, (S.N k)ᵀ * Q₁₁ * S.N k +
        ∑ j : p, S.M j * P * S.M j + S.Cᵀ * S.C = 0) ∧
      (S.Aᵀ * Q₁₂ + Q₁₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Q₁₂ * Shat.N k -
        ∑ j : p, S.M j * X * Shat.M j - S.Cᵀ * Shat.C = 0) ∧
      (Shat.Aᵀ * Q₂₁ + Q₂₁ * S.A + ∑ k : m, (Shat.N k)ᵀ * Q₂₁ * S.N k -
        ∑ j : p, Shat.M j * Xᵀ * S.M j - Shat.Cᵀ * S.C = 0) ∧
      (Shat.Aᵀ * Q₂₂ + Q₂₂ * Shat.A + ∑ k : m, (Shat.N k)ᵀ * Q₂₂ * Shat.N k +
        ∑ j : p, Shat.M j * Phat * Shat.M j + Shat.Cᵀ * Shat.C = 0) := by
  have hNsum : (∑ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
      (S.err Shat).N k) =
      Matrix.fromBlocks (∑ k : m, (S.N k)ᵀ * Q₁₁ * S.N k)
        (∑ k : m, (S.N k)ᵀ * Q₁₂ * Shat.N k)
        (∑ k : m, (Shat.N k)ᵀ * Q₂₁ * S.N k)
        (∑ k : m, (Shat.N k)ᵀ * Q₂₂ * Shat.N k) := by
    have hterm : ∀ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
        (S.err Shat).N k =
        Matrix.fromBlocks ((S.N k)ᵀ * Q₁₁ * S.N k) ((S.N k)ᵀ * Q₁₂ * Shat.N k)
          ((Shat.N k)ᵀ * Q₂₁ * S.N k) ((Shat.N k)ᵀ * Q₂₂ * Shat.N k) := fun k ↦ by
      rw [BqoRealization.err_N, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_zero]
      rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag]
    simp_rw [hterm, sum_fromBlocks_eq]
  have hMsum : (∑ j : p, (S.err Shat).M j * Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).M j) =
      Matrix.fromBlocks (∑ j : p, S.M j * P * S.M j)
        (-(∑ j : p, S.M j * X * Shat.M j))
        (-(∑ j : p, Shat.M j * Xᵀ * S.M j))
        (∑ j : p, Shat.M j * Phat * Shat.M j) := by
    have hterm : ∀ j : p, (S.err Shat).M j * Matrix.fromBlocks P X Xᵀ Phat * (S.err Shat).M j =
        Matrix.fromBlocks (S.M j * P * S.M j) (-(S.M j * X * Shat.M j))
          (-(Shat.M j * Xᵀ * S.M j)) (Shat.M j * Phat * Shat.M j) := fun j ↦ by
      rw [BqoRealization.err_M, fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    simp_rw [hterm, sum_fromBlocks_eq, Finset.sum_neg_distrib]
  have hCC : (S.err Shat).Cᵀ * (S.err Shat).C =
      Matrix.fromBlocks (S.Cᵀ * S.C) (-(S.Cᵀ * Shat.C)) (-(Shat.Cᵀ * S.C))
        (Shat.Cᵀ * Shat.C) := by
    rw [BqoRealization.err_C, concatCols_transpose_mul]
    simp only [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [BqoRealization.err_A, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero]
  rw [fromBlocks_diag_mul_fromBlocks, fromBlocks_mul_fromBlocks_diag, hNsum, hMsum, hCC,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [← sub_eq_add_neg, sub_sub]
  rw [show (∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C) = _ from rfl]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simpa [add_assoc] using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) h
    · ext i j; simpa [sub_eq_add_neg, add_assoc] using
        congrArg (fun M ↦ M (Sum.inl i) (Sum.inr j)) h
    · ext i j; simpa [sub_eq_add_neg, add_assoc] using
        congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) h
    · ext i j; simpa [add_assoc] using congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) h
  · rintro ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    have h₁₂' : S.Aᵀ * Q₁₂ + Q₁₂ * Shat.A + ∑ k : m, (S.N k)ᵀ * Q₁₂ * Shat.N k -
        (∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C) = 0 := by
      simpa [sub_add_eq_sub_sub] using h₁₂
    have h₂₁' : Shat.Aᵀ * Q₂₁ + Q₂₁ * S.A + ∑ k : m, (Shat.N k)ᵀ * Q₂₁ * S.N k -
        (∑ j : p, Shat.M j * Xᵀ * S.M j + Shat.Cᵀ * S.C) = 0 := by
      simpa [sub_add_eq_sub_sub] using h₂₁
    rw [h₁₁, h₁₂', h₂₁', h₂₂]
    ext i j; cases i <;> cases j <;> rfl

/-- Invertibility of the reachability generalized Lyapunov operator for the error system
`S.err Shat`. -/
theorem isUnit_err_biquadSylvOp_P {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    IsUnit (biquadSylvOp (S.err Shat).A (S.err Shat).A (S.err Shat).N (S.err Shat).N) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro P₁ P₂ hP
  have h0 : biquadSylvOp (S.err Shat).A (S.err Shat).A (S.err Shat).N (S.err Shat).N
      (P₁ - P₂) = 0 := by rw [map_sub, hP, sub_self]
  let P' := P₁ - P₂
  let P₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ P' (Sum.inl i) (Sum.inl j)
  let P₁₂ : Matrix n r ℝ := Matrix.of fun i j ↦ P' (Sum.inl i) (Sum.inr j)
  let P₂₁ : Matrix r n ℝ := Matrix.of fun i j ↦ P' (Sum.inr i) (Sum.inl j)
  let P₂₂ : Matrix r r ℝ := Matrix.of fun i j ↦ P' (Sum.inr i) (Sum.inr j)
  have hP'_eq : P' = Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ := by
    ext i j; cases i <;> cases j <;> rfl
  have hhom : (S.err Shat).A * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ +
      Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ * (S.err Shat).Aᵀ +
      ∑ k : m, (S.err Shat).N k * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ *
        ((S.err Shat).N k)ᵀ = 0 := by
    simpa [biquadSylvOp_apply, ← hP'_eq] using h0
  obtain ⟨h11, h12, h21, h22⟩ := (err_P_hom_eq_iff S Shat P₁₁ P₁₂ P₂₁ P₂₂).mp hhom
  have hu11 := isUnit_biquadSylvOp_of_bounds hA hA hN hN
  have hu12 := isUnit_biquadSylvOp_of_bounds hA hAhat hN hNhat
  have hu21 := isUnit_biquadSylvOp_of_bounds hAhat hA hNhat hN
  have hu22 := isUnit_biquadSylvOp_of_bounds hAhat hAhat hNhat hNhat
  have e11 : P₁₁ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu11 (E := 0)
      (by simpa [biquadSylvOp_apply, add_zero] using h11)).symm
  have e12 : P₁₂ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu12 (E := 0)
      (by simpa [biquadSylvOp_apply, add_zero] using h12)).symm
  have e21 : P₂₁ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu21 (E := 0)
      (by simpa [biquadSylvOp_apply, add_zero] using h21)).symm
  have e22 : P₂₂ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu22 (E := 0)
      (by simpa [biquadSylvOp_apply, add_zero] using h22)).symm
  have hP'0 : P' = 0 := by
    rw [hP'_eq, e11, e12, e21, e22]
    ext i j; cases i <;> cases j <;> rfl
  exact sub_eq_zero.mp hP'0

/-- Invertibility of the dual generalized Lyapunov operator for the error system `S.err Shat`. -/
theorem isUnit_err_biquadSylvOp_Q {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    IsUnit (biquadSylvOp (S.err Shat).Aᵀ (S.err Shat).Aᵀ
      (fun k ↦ ((S.err Shat).N k)ᵀ) (fun k ↦ ((S.err Shat).N k)ᵀ)) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro Q₁ Q₂ hQ
  have h0 : biquadSylvOp (S.err Shat).Aᵀ (S.err Shat).Aᵀ
      (fun k ↦ ((S.err Shat).N k)ᵀ) (fun k ↦ ((S.err Shat).N k)ᵀ) (Q₁ - Q₂) = 0 := by
    rw [map_sub, hQ, sub_self]
  let Q' := Q₁ - Q₂
  let Q₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ Q' (Sum.inl i) (Sum.inl j)
  let Q₁₂ : Matrix n r ℝ := Matrix.of fun i j ↦ Q' (Sum.inl i) (Sum.inr j)
  let Q₂₁ : Matrix r n ℝ := Matrix.of fun i j ↦ Q' (Sum.inr i) (Sum.inl j)
  let Q₂₂ : Matrix r r ℝ := Matrix.of fun i j ↦ Q' (Sum.inr i) (Sum.inr j)
  have hQ'_eq : Q' = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
    ext i j; cases i <;> cases j <;> rfl
  have hhom : (S.err Shat).Aᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ +
      Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * (S.err Shat).A +
      ∑ k : m, ((S.err Shat).N k)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ *
        (S.err Shat).N k = 0 := by
    simpa [biquadSylvOp_apply, Matrix.transpose_transpose, ← hQ'_eq] using h0
  obtain ⟨h11, h12, h21, h22⟩ := (err_Q_hom_eq_iff S Shat Q₁₁ Q₁₂ Q₂₁ Q₂₂).mp hhom
  have hu11 := isUnit_dualBiquadSylvOp_of_bounds hA hA hNT hNT
  have hu12 := isUnit_dualBiquadSylvOp_of_bounds hA hAhat hNT hNThat
  have hu21 := isUnit_dualBiquadSylvOp_of_bounds hAhat hA hNThat hNT
  have hu22 := isUnit_dualBiquadSylvOp_of_bounds hAhat hAhat hNThat hNThat
  have e11 : Q₁₁ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu11 (E := 0)
      (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_zero] using h11)).symm
  have e12 : Q₁₂ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu12 (E := 0)
      (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_zero] using h12)).symm
  have e21 : Q₂₁ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu21 (E := 0)
      (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_zero] using h21)).symm
  have e22 : Q₂₂ = 0 := by
    simpa using (biquadSylvSolve_eq_of_eq_of_isUnit hu22 (E := 0)
      (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_zero] using h22)).symm
  have hQ'0 : Q' = 0 := by
    rw [hQ'_eq, e11, e12, e21, e22]
    ext i j; cases i <;> cases j <;> rfl
  exact sub_eq_zero.mp hQ'0

/-- Error-system block Gramians `P_e` and `Q_e` are the unique solutions to the error-system
generalized Lyapunov equations. -/
theorem existsUnique_err_lyap {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    [Fintype p] {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    let P := reachGramian S
    let Phat := reachGramian Shat
    let X := crossReachGramian S Shat
    let Q := obsLyapSol S
    let Qhat := obsLyapSol Shat
    let Y := crossObsSylvSol S Shat
    let P_e := Matrix.fromBlocks P X Xᵀ Phat
    let Q_e := Matrix.fromBlocks Q Y Yᵀ Qhat
    let S_e := S.err Shat
    (S_e.A * P_e + P_e * S_e.Aᵀ + ∑ k : m, S_e.N k * P_e * (S_e.N k)ᵀ +
        S_e.B * S_e.Bᵀ = 0) ∧
    (∀ P' : Matrix (n ⊕ r) (n ⊕ r) ℝ,
      S_e.A * P' + P' * S_e.Aᵀ + ∑ k : m, S_e.N k * P' * (S_e.N k)ᵀ +
          S_e.B * S_e.Bᵀ = 0 → P' = P_e) ∧
    (S_e.Aᵀ * Q_e + Q_e * S_e.A + ∑ k : m, (S_e.N k)ᵀ * Q_e * S_e.N k +
        ∑ j : p, S_e.M j * P_e * S_e.M j + S_e.Cᵀ * S_e.C = 0) ∧
    (∀ Q' : Matrix (n ⊕ r) (n ⊕ r) ℝ,
      S_e.Aᵀ * Q' + Q' * S_e.A + ∑ k : m, (S_e.N k)ᵀ * Q' * S_e.N k +
          ∑ j : p, S_e.M j * P_e * S_e.M j + S_e.Cᵀ * S_e.C = 0 → Q' = Q_e) := by
  intro P Phat X Q Qhat Y P_e Q_e S_e
  have hP := reachGramian_eq hA hN
  have hPhat := reachGramian_eq hAhat hNhat
  have hX := crossReachGramian_eq hA hAhat hN hNhat
  have hQ := obsLyapSol_eq hA hNT
  have hQhat := obsLyapSol_eq hAhat hNThat
  have hY := crossObsSylvSol_eq hA hAhat hNT hNThat
  have hXT : Shat.A * Xᵀ + Xᵀ * S.Aᵀ + ∑ k : m, Shat.N k * Xᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ = 0 := by
    have ht := congrArg Matrix.transpose hX
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
    have hsum : (∑ k : m, (S.N k * X * (Shat.N k)ᵀ)ᵀ) =
        ∑ k : m, Shat.N k * Xᵀ * (S.N k)ᵀ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hsum] at ht
    calc Shat.A * Xᵀ + Xᵀ * S.Aᵀ + ∑ k : m, Shat.N k * Xᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ
        = Xᵀ * S.Aᵀ + Shat.A * Xᵀ + ∑ k : m, Shat.N k * Xᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ := by
            abel
      _ = 0 := ht
  have hYT : Shat.Aᵀ * Yᵀ + Yᵀ * S.A + ∑ k : m, (Shat.N k)ᵀ * Yᵀ * S.N k -
      ∑ j : p, Shat.M j * Xᵀ * S.M j - Shat.Cᵀ * S.C = 0 := by
    have ht := congrArg Matrix.transpose hY
    rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero] at ht
    have hsum1 : (∑ k : m, ((S.N k)ᵀ * Y * Shat.N k)ᵀ) =
        ∑ k : m, (Shat.N k)ᵀ * Yᵀ * S.N k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsum2 : (∑ j : p, (S.M j * X * Shat.M j)ᵀ) =
        ∑ j : p, Shat.M j * Xᵀ * S.M j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, (hM j).eq, (hMhat j).eq, Matrix.mul_assoc]
    rw [hsum1, hsum2] at ht
    calc Shat.Aᵀ * Yᵀ + Yᵀ * S.A + ∑ k : m, (Shat.N k)ᵀ * Yᵀ * S.N k -
          ∑ j : p, Shat.M j * Xᵀ * S.M j - Shat.Cᵀ * S.C
        = Yᵀ * S.A + Shat.Aᵀ * Yᵀ + ∑ k : m, (Shat.N k)ᵀ * Yᵀ * S.N k -
            ∑ j : p, Shat.M j * Xᵀ * S.M j - Shat.Cᵀ * S.C := by abel
      _ = 0 := ht
  have hPe_eq := (err_P_eq_iff S Shat P X Xᵀ Phat).mpr ⟨hP, hX, hXT, hPhat⟩
  have hQe_eq := (err_Q_eq_iff S Shat P X Phat Q Y Yᵀ Qhat).mpr ⟨hQ, hY, hYT, hQhat⟩
  have hPuS := (existsUnique_reachGramian_and_obsLyapSol hA hM hN hNT).2.2.1
  have hPuShat := (existsUnique_reachGramian_and_obsLyapSol hAhat hMhat hNhat hNThat).2.2.1
  have hQuS := (existsUnique_reachGramian_and_obsLyapSol hA hM hN hNT).2.2.2
  have hQuShat := (existsUnique_reachGramian_and_obsLyapSol hAhat hMhat hNhat hNThat).2.2.2
  have hSylv1 := existsUnique_sylv_E_F hA hAhat hN hNhat hNT hNThat
  have hSylv2 := existsUnique_sylv_E_F hAhat hA hNhat hN hNThat hNT
  refine ⟨hPe_eq, fun P' hP' ↦ ?_, hQe_eq, fun Q' hQ' ↦ ?_⟩
  · let P₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ P' (Sum.inl i) (Sum.inl j)
    let P₁₂ : Matrix n r ℝ := Matrix.of fun i j ↦ P' (Sum.inl i) (Sum.inr j)
    let P₂₁ : Matrix r n ℝ := Matrix.of fun i j ↦ P' (Sum.inr i) (Sum.inl j)
    let P₂₂ : Matrix r r ℝ := Matrix.of fun i j ↦ P' (Sum.inr i) (Sum.inr j)
    have hP'_eq : P' = Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ := by
      ext i j; cases i <;> cases j <;> rfl
    rw [hP'_eq] at hP'
    obtain ⟨h11, h12, h21, h22⟩ := (err_P_eq_iff S Shat P₁₁ P₁₂ P₂₁ P₂₂).mp hP'
    have e11 : P₁₁ = P := hPuS.unique h11 hP
    have e12 : P₁₂ = X := (hSylv1 (S.B * Shat.Bᵀ) 0).1.unique h12 hX
    have e21 : P₂₁ = Xᵀ := (hSylv2 (Shat.B * S.Bᵀ) 0).1.unique h21 hXT
    have e22 : P₂₂ = Phat := hPuShat.unique h22 hPhat
    rw [hP'_eq, e11, e12, e21, e22]
  · let Q₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ Q' (Sum.inl i) (Sum.inl j)
    let Q₁₂ : Matrix n r ℝ := Matrix.of fun i j ↦ Q' (Sum.inl i) (Sum.inr j)
    let Q₂₁ : Matrix r n ℝ := Matrix.of fun i j ↦ Q' (Sum.inr i) (Sum.inl j)
    let Q₂₂ : Matrix r r ℝ := Matrix.of fun i j ↦ Q' (Sum.inr i) (Sum.inr j)
    have hQ'_eq : Q' = Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ := by
      ext i j; cases i <;> cases j <;> rfl
    rw [hQ'_eq] at hQ'
    obtain ⟨h11, h12, h21, h22⟩ := (err_Q_eq_iff S Shat P X Phat Q₁₁ Q₁₂ Q₂₁ Q₂₂).mp hQ'
    have e11 : Q₁₁ = Q := hQuS.unique (by simpa [add_assoc] using h11)
      (by simpa [add_assoc] using hQ)
    have e12 : Q₁₂ = Y := (hSylv1 0 (-(∑ j : p, S.M j * X * Shat.M j + S.Cᵀ * Shat.C))).2.unique
      (by convert h12 using 1; abel) (by convert hY using 1; abel)
    have e21 : Q₂₁ = Yᵀ :=
      (hSylv2 0 (-(∑ j : p, Shat.M j * Xᵀ * S.M j + Shat.Cᵀ * S.C))).2.unique
        (by convert h21 using 1; abel) (by convert hYT using 1; abel)
    have e22 : Q₂₂ = Qhat := hQuShat.unique (by simpa [add_assoc] using h22)
      (by simpa [add_assoc] using hQhat)
    rw [hQ'_eq, e11, e12, e21, e22]

/-- Block formula for the reachability Gramian of the error system `S.err Shat`. -/
theorem reachGramian_err {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2) :
    reachGramian (S.err Shat) =
      Matrix.fromBlocks (reachGramian S) (crossReachGramian S Shat)
        (crossReachGramian S Shat)ᵀ (reachGramian Shat) := by
  have hu := isUnit_err_biquadSylvOp_P hA hAhat hN hNhat
  have hP := reachGramian_eq hA hN
  have hPhat := reachGramian_eq hAhat hNhat
  have hX := crossReachGramian_eq hA hAhat hN hNhat
  have hXT : Shat.A * (crossReachGramian S Shat)ᵀ + (crossReachGramian S Shat)ᵀ * S.Aᵀ +
      ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ = 0 := by
    have ht := congrArg Matrix.transpose hX
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
    have hsum : (∑ k : m, (S.N k * crossReachGramian S Shat * (Shat.N k)ᵀ)ᵀ) =
        ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hsum] at ht
    calc Shat.A * (crossReachGramian S Shat)ᵀ + (crossReachGramian S Shat)ᵀ * S.Aᵀ +
          ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ
        = (crossReachGramian S Shat)ᵀ * S.Aᵀ + Shat.A * (crossReachGramian S Shat)ᵀ +
            ∑ k : m, Shat.N k * (crossReachGramian S Shat)ᵀ * (S.N k)ᵀ + Shat.B * S.Bᵀ := by
            abel
      _ = 0 := ht
  have hPe_eq := (err_P_eq_iff S Shat (reachGramian S) (crossReachGramian S Shat)
    (crossReachGramian S Shat)ᵀ (reachGramian Shat)).mpr ⟨hP, hX, hXT, hPhat⟩
  exact biquadSylvSolve_eq_of_eq_of_isUnit hu (by simpa [biquadSylvOp_apply] using hPe_eq)

/-- Block formula for the dual Lyapunov solution of the error system `S.err Shat`. -/
theorem obsLyapSol_err {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    [Fintype p] {S : BqoRealization n m p} {Shat : BqoRealization r m p} {α β αhat βhat : ℝ}
    (hA : IsExpDecay S.A α β) (hAhat : IsExpDecay Shat.A αhat βhat)
    (hM : ∀ j, (S.M j).IsSymm) (hMhat : ∀ j, (Shat.M j).IsSymm)
    (hN : l2OpNorm S.Nmat ^ 2 < 2 * α / β ^ 2)
    (hNhat : l2OpNorm Shat.Nmat ^ 2 < 2 * αhat / βhat ^ 2)
    (hNT : l2OpNorm S.NTmat ^ 2 < 2 * α / β ^ 2)
    (hNThat : l2OpNorm Shat.NTmat ^ 2 < 2 * αhat / βhat ^ 2) :
    obsLyapSol (S.err Shat) =
      Matrix.fromBlocks (obsLyapSol S) (crossObsSylvSol S Shat)
        (crossObsSylvSol S Shat)ᵀ (obsLyapSol Shat) := by
  have hu := isUnit_err_biquadSylvOp_Q hA hAhat hNT hNThat
  have hPe := reachGramian_err hA hAhat hN hNhat
  have heq := (existsUnique_err_lyap hA hAhat hM hMhat hN hNhat hNT hNThat).2.2.1
  rw [← hPe] at heq
  exact biquadSylvSolve_eq_of_eq_of_isUnit hu
    (by simpa [biquadSylvOp_apply, Matrix.transpose_transpose, add_assoc] using heq)

end Section3Theorems

end Papers.arxiv_2607_19507
