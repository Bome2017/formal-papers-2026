module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346, https://arxiv.org/abs/2607.01346. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.LpError
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_01346.Algorithm
public import Papers.arxiv_2607_01346.Continuous
public import Papers.arxiv_2607_01346.Discretization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Test Problem, Convergence Analysis, and Non-$P_1$ Witnesses

Formalizes Section 5 (Numerical Results) of Shaw and Anistratov (*Hybrid Two-Level Transport
Method with Solution Decomposition in Macro and Micro Components*, `arXiv:2607.01346`), together
with supplemental non-$P_1$ non-vacuity witnesses for the continuous and discrete MMT systems:

1. **Three-region slab test problem** (`testProblemMesh`, `testProblemSigmaT`,
   `testProblemSigmaS`, `testProblemQ`, `barrierOpticalThickness_testProblem`,
   `slabOpticalThickness_testProblem`, `testProblemUniformMesh`, `testProblemZone`,
   `testProblem_existsUnique_loqd`).
2. **Error metrics, figure of merit, and convergence** (`l2RelError`, `figureOfMerit`,
   `l2RelVariance_inv_nat_scaling`, `figureOfMerit_scaling_invariance`,
   `figureOfMerit_gt_of_var_runtime_lt`, `hmmt_l2_convergence_rate`, `slabCellProbMeasure`,
   `hmmt_slabMesh_l2_convergence_rate`, `sampleAvg_mse_eq_div`,
   `hmmt_mse_lt_mc_of_variance_reduction`).
3. **Signed incoming integral bridge and non-$P_1$ witnesses** (`inflowFluxNeg_eq_neg_integral`,
   `inflowCurrentNeg_eq_neg_integral`, `nonP1Slab_isSlabTransportSolution`,
   `nonP1Slab_isSlabMMTSolution`, `nonP1_hmmtStep_fixedPoint_and_balance`,
   `exists_nonvacuous_hmmt_l2_convergence_witness`).

## Source correspondence

* `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv.tex`:
  Section 2 incoming moments (lines 171--174) and Section 5 (`\label{tab:problem_description}`,
  lines 319--420).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01346

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Three-Region Heterogeneous Slab Test Problem -/

section TestProblem

/-- Heterogeneous 4-zone slab partition `[0, 5, 10, 12, 20]` for the Section 5 test problem. -/
def testProblemMesh : Fin 5 → ℝ := ![0, 5, 10, 12, 20]
/-- Definitional unfolding of `testProblemMesh`. -/
theorem testProblemMesh_def : testProblemMesh = ![0, 5, 10, 12, 20] := rfl
/-- Piecewise-constant total cross sections $\Sigma_t = [1, 1, 5, 1]$ across the 4 zones. -/
def testProblemSigmaT : Fin 4 → ℝ := ![1, 1, 5, 1]
/-- Definitional unfolding of `testProblemSigmaT`. -/
theorem testProblemSigmaT_def : testProblemSigmaT = ![1, 1, 5, 1] := rfl
/-- Piecewise-constant scattering cross sections $\Sigma_s = [0.8, 0.8, 4, 0.8]$. -/
noncomputable def testProblemSigmaS : Fin 4 → ℝ := ![4 / 5, 4 / 5, 4, 4 / 5]
/-- Definitional unfolding of `testProblemSigmaS`. -/
theorem testProblemSigmaS_def : testProblemSigmaS = ![4 / 5, 4 / 5, 4, 4 / 5] := rfl
/-- Piecewise-constant external distributed source $q = [1, 0, 0, 0]$. -/
def testProblemQ : Fin 4 → ℝ := ![1, 0, 0, 0]
/-- Definitional unfolding of `testProblemQ`. -/
theorem testProblemQ_def : testProblemQ = ![1, 0, 0, 0] := rfl

/-- Cell optical thickness $\tau_i = \Sigma_{t,i} \Delta x_i$. -/
def cellOpticalThickness {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) (i : Fin I) : ℝ :=
  σt i * cellWidth x i
/-- Definitional unfolding of `cellOpticalThickness`. -/
theorem cellOpticalThickness_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) (i : Fin I) :
    cellOpticalThickness x σt i = σt i * cellWidth x i := rfl
/-- Total optical thickness $\sum_i \Sigma_{t,i} \Delta x_i$ of the slab. -/
def slabOpticalThickness {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, cellOpticalThickness x σt i
/-- Definitional unfolding of `slabOpticalThickness`. -/
theorem slabOpticalThickness_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt : Fin I → ℝ) :
    slabOpticalThickness x σt = ∑ i : Fin I, cellOpticalThickness x σt i := rfl

/-- `testProblemMesh` is a valid slab mesh on `[0, 20]`. -/
theorem isSlabMesh_testProblemMesh : IsSlabMesh 20 testProblemMesh :=
  ⟨by norm_num, Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [testProblemMesh_def], rfl, rfl⟩
/-- The barrier region `[10, 12]` has optical thickness `10`. -/
theorem barrierOpticalThickness_testProblem :
    cellOpticalThickness testProblemMesh testProblemSigmaT 2 = 10 := by
  norm_num [cellOpticalThickness_def, cellWidth_def, testProblemMesh_def, testProblemSigmaT_def]
/-- The entire `[0, 20]` test-problem slab has total optical thickness `28`. -/
theorem slabOpticalThickness_testProblem :
    slabOpticalThickness testProblemMesh testProblemSigmaT = 28 := by
  rw [slabOpticalThickness_def, Fin.sum_univ_four]
  norm_num [cellOpticalThickness_def, cellWidth_def, testProblemMesh_def, testProblemSigmaT_def]

/-- Uniform mesh on `[0, 20]` with $\Delta x = 2^{-k}$ ($20 \cdot 2^k$ cells). -/
noncomputable def testProblemUniformMesh (k : ℕ) : Fin (20 * 2 ^ k + 1) → ℝ :=
  fun j ↦ (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
/-- Definitional unfolding of `testProblemUniformMesh`. -/
theorem testProblemUniformMesh_def (k : ℕ) (j : Fin (20 * 2 ^ k + 1)) :
    testProblemUniformMesh k j = (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := rfl

/-- `testProblemUniformMesh k` is a valid slab mesh on `[0, 20]` for every refinement `k`. -/
theorem isSlabMesh_testProblemUniformMesh (k : ℕ) : IsSlabMesh 20 (testProblemUniformMesh k) := by
  have hk1 : 1 ≤ 20 * 2 ^ k := by have := Nat.one_le_pow k 2 (by norm_num); omega
  refine ⟨hk1, fun i j hij ↦ by
      simpa only [testProblemUniformMesh_def] using
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (by positivity),
    by simp [testProblemUniformMesh_def], ?_⟩
  simp only [testProblemUniformMesh_def, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [mul_assoc, ← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

/-- Uniform cell width $2^{-k}$ of `testProblemUniformMesh k`. -/
theorem cellWidth_testProblemUniformMesh (k : ℕ) (i : Fin (20 * 2 ^ k)) :
    cellWidth (testProblemUniformMesh k) i = (2 : ℝ) ^ (-(k : ℤ)) := by
  simp only [cellWidth_def, testProblemUniformMesh_def, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]; ring

/-- Material zone map on `[0, 20]`: zones `[0,5), [5,10), [10,12), [12,20]`. -/
noncomputable def testProblemZone (t : ℝ) : Fin 4 :=
  if t < 5 then 0 else if t < 10 then 1 else if t < 12 then 2 else 3
/-- Definitional unfolding of `testProblemZone`. -/
theorem testProblemZone_def (t : ℝ) :
    testProblemZone t = if t < 5 then 0 else if t < 10 then 1 else if t < 12 then 2 else 3 := rfl

/-- Unique discrete LOQD solvability on `testProblemUniformMesh k` (including $k = 3$). -/
theorem testProblem_existsUnique_loqd (k : ℕ)
    (E : Fin (20 * 2 ^ k + 1) → ℝ) (EBar : Fin (20 * 2 ^ k) → ℝ)
    (C_L C_R φInPos jInPos φInNeg jInNeg : ℝ) (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i)
    (hCL : C_L < 0) (hCR : 0 < C_R) :
    let x := testProblemUniformMesh k
    let σt := fun i : Fin (20 * 2 ^ k) ↦ testProblemSigmaT (testProblemZone (x i.castSucc))
    let σs := fun i : Fin (20 * 2 ^ k) ↦ testProblemSigmaS (testProblemZone (x i.castSucc))
    let q := fun i : Fin (20 * 2 ^ k) ↦ testProblemQ (testProblemZone (x i.castSucc))
    ∃! sol : (Fin (20 * 2 ^ k + 1) → ℝ) × (Fin (20 * 2 ^ k) → ℝ) ×
        (Fin (20 * 2 ^ k + 1) → ℝ),
      IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
        sol.1 sol.2.2 sol.2.1 := by
  intro x σt σs q
  have hdx : ∀ i, 0 < cellWidth x i :=
    fun i ↦ cellWidth_pos (isSlabMesh_testProblemUniformMesh k).strictMono i
  have hσt : ∀ i, 0 < σt i := fun i ↦ by
    dsimp only [σt]; generalize testProblemZone (x i.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def]
  have hσs : ∀ i, σs i ≤ σt i := fun i ↦ by
    dsimp only [σs, σt]; generalize testProblemZone (x i.castSucc) = z
    fin_cases z <;> norm_num [testProblemSigmaT_def, testProblemSigmaS_def]
  exact existsUnique_discreteLOQD x σt σs q EBar E C_L C_R φInPos jInPos φInNeg jInNeg
    hdx hσt hσs hE hEBar hCL hCR

end TestProblem

/-! ### 2. Error Metrics, Figure of Merit, and Convergence Analysis -/

section ResultsAnalysis

/-- Discrete $L_2$ relative error $\|\varphi_{\mathrm{approx}} - \varphi_{\mathrm{ref}}\|_2 /
\|\varphi_{\mathrm{ref}}\|_2$. -/
noncomputable def l2RelError {n : ℕ} (φRef φApprox : Fin n → ℝ) : ℝ :=
  discreteL2Norm (fun i ↦ φApprox i - φRef i) / discreteL2Norm φRef
/-- Definitional unfolding of `l2RelError`. -/
theorem l2RelError_def {n : ℕ} (φRef φApprox : Fin n → ℝ) :
    l2RelError φRef φApprox = discreteL2Norm (fun i ↦ φApprox i - φRef i) / discreteL2Norm φRef :=
  rfl
/-- Monte Carlo Figure of Merit $\mathrm{FOM} = (\|\sigma^2\|_2\,\tau)^{-1}$. -/
noncomputable def figureOfMerit {n : ℕ} (relVar : Fin n → ℝ) (τ : ℝ) : ℝ :=
  (discreteL2Norm relVar * τ)⁻¹
/-- Definitional unfolding of `figureOfMerit`. -/
theorem figureOfMerit_def {n : ℕ} (relVar : Fin n → ℝ) (τ : ℝ) :
    figureOfMerit relVar τ = (discreteL2Norm relVar * τ)⁻¹ := rfl

/-- Scaling of `discreteL2Norm` under $N^{-1}$ variance decay and FOM invariance under $N$. -/
theorem l2RelVariance_inv_nat_scaling {n N : ℕ} (hN : 0 < N) (v : Fin n → ℝ) :
    discreteL2Norm (fun i ↦ (N : ℝ)⁻¹ * v i) = (N : ℝ)⁻¹ * discreteL2Norm v := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [discreteL2Norm_def, discreteL2Norm_def]; simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hNpos.le)]

/-- Exact invariance of `figureOfMerit` under $N^{-1}$ variance scaling and $N\tau$ runtime scaling
for `0 < N`. -/
theorem figureOfMerit_scaling_invariance {n N : ℕ} (hN : 0 < N) (relVar₁ : Fin n → ℝ) (τ₁ : ℝ) :
    figureOfMerit (fun i ↦ (N : ℝ)⁻¹ * relVar₁ i) ((N : ℝ) * τ₁) =
      figureOfMerit relVar₁ τ₁ := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [figureOfMerit_def, figureOfMerit_def, l2RelVariance_inv_nat_scaling hN,
    show (N : ℝ)⁻¹ * discreteL2Norm relVar₁ * ((N : ℝ) * τ₁) =
      discreteL2Norm relVar₁ * τ₁ by field_simp [hNne]]

/-- Strictly smaller variance-runtime product yields a strictly higher Figure of Merit when
`0 < discreteL2Norm relVarH` and `0 < τH`. -/
theorem figureOfMerit_gt_of_var_runtime_lt {n : ℕ} {relVarH relVarMC : Fin n → ℝ}
    {τH τMC : ℝ} (hvH : 0 < discreteL2Norm relVarH) (hτH : 0 < τH)
    (hprod : discreteL2Norm relVarH * τH < discreteL2Norm relVarMC * τMC) :
    figureOfMerit relVarMC τMC < figureOfMerit relVarH τH := by
  rw [figureOfMerit_def, figureOfMerit_def]; exact inv_strictAnti₀ (mul_pos hvH hτH) hprod

private lemma eLpNorm_ofReal_two_toReal {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {h : α → ℝ} (hm : AEStronglyMeasurable h μ) :
    (eLpNorm h (ENNReal.ofReal 2) μ).toReal = (∫ y, |h y| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (by positivity), one_div]; simp [Real.norm_eq_abs]

/-- **General $O(\Delta x) + O(N^{-1/2})$ $L^2(P \otimes \nu)$ Convergence Theorem for HMMT**:
combines deterministic $O(\Delta x)$ bias with the Rio / Marcinkiewicz--Zygmund $L^2$ Monte Carlo
error bound. -/
theorem hmmt_l2_convergence_rate {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure P] [SFinite ν] {N : ℕ} (i₀ : Fin N)
    {φExact φMacro σ : E → ℝ} {X : Fin N → E → Ω → ℝ} {C₁ Δx : ℝ}
    (hXmeas : ∀ k : Fin N, AEStronglyMeasurable (fun z : Ω × E ↦ X k z.2 z.1) (P.prod ν))
    (hX : ∀ x : E, ∀ k : Fin N, MemLp (X k x) (ENNReal.ofReal 2) P)
    (hindep : ∀ x : E, iIndepFun (fun k ↦ X k x) P)
    (hmean : ∀ x : E, ∀ k : Fin N, ∫ ω, X k x ω ∂P = ∫ ω, X i₀ x ω ∂P)
    (hbound : ∀ x : E, ∀ k : Fin N, (∫ ω, |X k x ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ σ x)
    (hσ_int : Integrable (fun x : E ↦ (σ x) ^ (2 : ℝ)) ν)
    (hdisc_lp : MemLp (fun x : E ↦ φExact x - (φMacro x + ∫ ω', X i₀ x ω' ∂P))
      (ENNReal.ofReal 2) ν)
    (hdisc_le : (∫ x : E, |φExact x - (φMacro x + ∫ ω', X i₀ x ω' ∂P)| ^ (2 : ℝ) ∂ν) ^
      (1 / 2 : ℝ) ≤ C₁ * Δx) :
    (∫ ω : Ω, (∫ x : E,
        |φExact x - (φMacro x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) ∂P) ^
        (1 / 2 : ℝ) ≤
      C₁ * Δx + 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (σ x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
  let g : E → ℝ := fun x ↦ φExact x - (φMacro x + ∫ ω', X i₀ x ω' ∂P)
  let f₁ : Ω × E → ℝ := fun z ↦ g z.2
  let f₂ : Ω × E → ℝ := fun z ↦ (∫ ω', X i₀ z.2 ω' ∂P) - (N : ℝ)⁻¹ * ∑ k : Fin N, X k z.2 z.1
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hf₁_lp : MemLp f₁ (ENNReal.ofReal 2) (P.prod ν) :=
    hdisc_lp.comp_measurePreserving measurePreserving_snd
  have hf₂_meas : AEStronglyMeasurable f₂ (P.prod ν) :=
    ((hXmeas i₀).prod_swap.integral_prod_right').comp_snd.sub
      (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum Finset.univ
        fun k _ ↦ hXmeas k))
  have hf₂_lp : MemLp f₂ (ENNReal.ofReal 2) (P.prod ν) := by
    rw [hp2, memLp_two_iff_integrable_sq hf₂_meas]
    simpa only [Real.rpow_two, sq_abs] using integrable_abs_integral_sub_sampleAvg_rpow_prod
      (P := P) (ν := ν) i₀ (le_rfl : (2 : ℝ) ≤ 2) hXmeas hX hindep hmean hbound hσ_int
  have hsum_lp := hf₁_lp.add hf₂_lp
  have hsum_int : Integrable (fun z : Ω × E ↦ |(f₁ + f₂) z| ^ (2 : ℝ)) (P.prod ν) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2), Real.norm_eq_abs] using
      hsum_lp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have htri : (eLpNorm (f₁ + f₂) (ENNReal.ofReal 2) (P.prod ν)).toReal ≤
      (eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal +
      (eLpNorm f₂ (ENNReal.ofReal 2) (P.prod ν)).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁_lp.eLpNorm_ne_top,
      hf₂_lp.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))).trans_eq
      (ENNReal.toReal_add hf₁_lp.eLpNorm_ne_top hf₂_lp.eLpNorm_ne_top)
  have hmp_eq : (eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal =
      (eLpNorm g (ENNReal.ofReal 2) ν).toReal := by
    rw [show f₁ = g ∘ Prod.snd from rfl,
      eLpNorm_comp_measurePreserving hdisc_lp.aestronglyMeasurable measurePreserving_snd]
  have hf₂_le := rpow_integral_prod_abs_integral_sub_sampleAvg_le (P := P) (ν := ν) i₀
    (le_rfl : (2 : ℝ) ≤ 2) hXmeas hX hindep hmean hbound hσ_int
  rw [show √((2 : ℝ) - 1) = 1 by norm_num, mul_one] at hf₂_le
  have hrew : ∀ ω : Ω,
      (∫ x : E, |φExact x - (φMacro x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) =
        ∫ x : E, |(f₁ + f₂) (ω, x)| ^ (2 : ℝ) ∂ν := fun ω ↦
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [show φExact x - (φMacro x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω) = (f₁ + f₂) (ω, x) from by
        dsimp only [Pi.add_apply, f₁, f₂, g]; ring])
  calc (∫ ω : Ω, (∫ x : E,
        |φExact x - (φMacro x + (N : ℝ)⁻¹ * ∑ k : Fin N, X k x ω)| ^ (2 : ℝ) ∂ν) ∂P) ^
        (1 / 2 : ℝ)
      = (eLpNorm (f₁ + f₂) (ENNReal.ofReal 2) (P.prod ν)).toReal := by
          simp_rw [hrew]; rw [← integral_prod (fun z : Ω × E ↦ |(f₁ + f₂) z| ^ (2 : ℝ)) hsum_int,
            ← eLpNorm_ofReal_two_toReal hsum_lp.aestronglyMeasurable]
    _ ≤ (eLpNorm f₁ (ENNReal.ofReal 2) (P.prod ν)).toReal +
          (eLpNorm f₂ (ENNReal.ofReal 2) (P.prod ν)).toReal := htri
    _ = (∫ x : E, |g x| ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫ z : Ω × E, |f₂ z| ^ (2 : ℝ) ∂(P.prod ν)) ^ (1 / 2 : ℝ) := by
          rw [hmp_eq, eLpNorm_ofReal_two_toReal hdisc_lp.aestronglyMeasurable,
            eLpNorm_ofReal_two_toReal hf₂_meas]
    _ ≤ C₁ * Δx + 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∫ x : E, (σ x) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
          add_le_add hdisc_le hf₂_le

/-- Cell-width-weighted spatial probability measure $\sum_i (\Delta x_i / X)\delta_i$ on `Fin I`. -/
noncomputable def slabCellProbMeasure {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) : Measure (Fin I) :=
  Measure.sum fun i : Fin I ↦ ENNReal.ofReal (cellWidth x i / X) • Measure.dirac i

/-- Definitional unfolding of `slabCellProbMeasure`. -/
theorem slabCellProbMeasure_def {I : ℕ} (X : ℝ) (x : Fin (I + 1) → ℝ) :
    slabCellProbMeasure X x =
      Measure.sum fun i : Fin I ↦ ENNReal.ofReal (cellWidth x i / X) • Measure.dirac i := rfl

private lemma slabCellProbMeasure_isProb {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) : IsProbabilityMeasure (slabCellProbMeasure X x) := by
  refine ⟨?_⟩
  rw [slabCellProbMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (cellWidth_pos hmesh.strictMono i).le hmesh.X_pos.le,
    ← Finset.sum_div, sum_cellWidth_eq_X hmesh, div_self hmesh.X_pos.ne', ENNReal.ofReal_one]

private lemma integral_slabCellProbMeasure {I : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ}
    (hmesh : IsSlabMesh X x) (f : Fin I → ℝ) :
    ∫ i : Fin I, f i ∂(slabCellProbMeasure X x) = ∑ i : Fin I, (cellWidth x i / X) * f i := by
  have : IsProbabilityMeasure (slabCellProbMeasure X x) := slabCellProbMeasure_isProb hmesh
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real, slabCellProbMeasure_def, Measure.sum_apply _ (measurableSet_singleton i),
    tsum_fintype]
  have hsingle : ∑ j : Fin I, ENNReal.ofReal (cellWidth x j / X) * (Measure.dirac j) {i} =
      ENNReal.ofReal (cellWidth x i / X) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Measure.dirac_apply', hji]) (by simp)]
    simp [Measure.dirac_apply']
  simp only [smul_apply, smul_eq_mul] at hsingle ⊢
  rw [hsingle, ENNReal.toReal_ofReal (div_nonneg (cellWidth_pos hmesh.strictMono i).le
    hmesh.X_pos.le)]

/-- **Mesh-weighted $O(\Delta x) + O(N^{-1/2})$ HMMT Convergence Theorem** on `IsSlabMesh X x`. -/
theorem hmmt_slabMesh_l2_convergence_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I N : ℕ} {X : ℝ} {x : Fin (I + 1) → ℝ} (hmesh : IsSlabMesh X x)
    (i₀ : Fin N) {φExact φMacro σ : Fin I → ℝ} {X_mc : Fin N → Fin I → Ω → ℝ} {C₁ Δx : ℝ}
    (hXmeas : ∀ k : Fin N, ∀ i : Fin I, Measurable (X_mc k i))
    (hX : ∀ i : Fin I, ∀ k : Fin N, MemLp (X_mc k i) (ENNReal.ofReal 2) P)
    (hindep : ∀ i : Fin I, iIndepFun (fun k ↦ X_mc k i) P)
    (hmean : ∀ i : Fin I, ∀ k : Fin N, ∫ ω, X_mc k i ω ∂P = ∫ ω, X_mc i₀ i ω ∂P)
    (hbound : ∀ i : Fin I, ∀ k : Fin N, (∫ ω, |X_mc k i ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ σ i)
    (hdisc_le : (∑ i : Fin I, (cellWidth x i / X) *
        |φExact i - (φMacro i + ∫ ω', X_mc i₀ i ω' ∂P)| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ C₁ * Δx) :
    (∫ ω : Ω, (∑ i : Fin I, (cellWidth x i / X) *
        |φExact i - (φMacro i + (N : ℝ)⁻¹ * ∑ k : Fin N, X_mc k i ω)| ^ (2 : ℝ)) ∂P) ^
        (1 / 2 : ℝ) ≤
      C₁ * Δx + 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∑ i : Fin I, (cellWidth x i / X) * (σ i) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure (slabCellProbMeasure X x) := slabCellProbMeasure_isProb hmesh
  have hXprod : ∀ k : Fin N, AEStronglyMeasurable (fun z : Ω × Fin I ↦ X_mc k z.2 z.1)
      (P.prod (slabCellProbMeasure X x)) := fun k ↦
    (measurable_from_prod_countable_left fun i : Fin I ↦ hXmeas k i).aestronglyMeasurable
  have hdisc_lp : MemLp (fun i : Fin I ↦ φExact i - (φMacro i + ∫ ω', X_mc i₀ i ω' ∂P))
      (ENNReal.ofReal 2) (slabCellProbMeasure X x) := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable]
    exact Integrable.of_finite
  have hdisc_ν : (∫ i : Fin I, |φExact i - (φMacro i + ∫ ω', X_mc i₀ i ω' ∂P)| ^ (2 : ℝ)
      ∂(slabCellProbMeasure X x)) ^ (1 / 2 : ℝ) ≤ C₁ * Δx := by
    rwa [integral_slabCellProbMeasure hmesh]
  have hrate := hmmt_l2_convergence_rate (P := P) (ν := slabCellProbMeasure X x) i₀ hXprod hX
    hindep hmean hbound Integrable.of_finite hdisc_lp hdisc_ν
  simpa only [integral_slabCellProbMeasure hmesh] using hrate

/-- Exact sample-average MSE identity: $\mathbb{E}[(m - N^{-1}\sum_k X_k)^2] = V / N$. -/
theorem sampleAvg_mse_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ} {m V : ℝ}
    (hX : ∀ k : Fin N, MemLp (X k) (ENNReal.ofReal 2) P) (hindep : iIndepFun X P)
    (hmean : ∀ k : Fin N, ∫ ω, X k ω ∂P = m)
    (hvar : ∀ k : Fin N, ∫ ω, (X k ω - m) ^ 2 ∂P = V) :
    ∫ ω : Ω, (m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω) ^ 2 ∂P = V / (N : ℝ) := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Y : Fin N → Ω → ℝ := fun k ω ↦ X k ω - m
  have hY_lp : ∀ k, MemLp (Y k) 2 P := fun k ↦ by rw [← hp2]; exact (hX k).sub (memLp_const m)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    rw [integral_sub ((hX k).integrable (by norm_num)) (integrable_const m), hmean k,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_prod : ∀ k l : Fin N, Integrable (fun ω ↦ Y k ω * Y l ω) P := fun k l ↦ by
    refine Integrable.mono' (((hY_lp k).integrable_sq.add (hY_lp l).integrable_sq).div_const 2)
      ((hY_lp k).aestronglyMeasurable.mul (hY_lp l).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Y k ω| - |Y l ω|), sq_abs (Y k ω), sq_abs (Y l ω)]
  have hcross : ∀ {k l : Fin N}, k ≠ l → ∫ ω, Y k ω * Y l ω ∂P = 0 := fun {k l} hkl ↦ by
    have hY_ind := (hindep.indepFun hkl).comp (φ := fun y : ℝ ↦ y - m)
      (ψ := fun y : ℝ ↦ y - m) (continuous_id.sub continuous_const).measurable
      (continuous_id.sub continuous_const).measurable
    change ∫ ω, ((fun y : ℝ ↦ y - m) ∘ X k) ω * ((fun y : ℝ ↦ y - m) ∘ X l) ω ∂P = 0
    rw [hY_ind.integral_fun_mul_eq_mul_integral (hY_lp k).aestronglyMeasurable
      (hY_lp l).aestronglyMeasurable, show (∫ x : Ω, ((fun y : ℝ ↦ y - m) ∘ X k) x ∂P) =
      ∫ ω, Y k ω ∂P from rfl, hY_mean k, zero_mul]
  have hrew : (fun ω ↦ (m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω) ^ 2) =
      fun ω ↦ (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin N, ∑ l : Fin N, Y k ω * Y l ω := by
    ext ω
    have hdiff : m - (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω = -((N : ℝ)⁻¹ * ∑ k : Fin N, Y k ω) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNpos.ne']; ring
    rw [hdiff, neg_sq, mul_pow, sq (∑ k : Fin N, Y k ω), Finset.sum_mul_sum]
  rw [hrew, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hY_prod k l]
  have hsum : ∑ k : Fin N, ∫ ω, ∑ l : Fin N, Y k ω * Y l ω ∂P = (N : ℝ) * V := by
    calc ∑ k : Fin N, ∫ ω, ∑ l : Fin N, Y k ω * Y l ω ∂P
        = ∑ k : Fin N, ∑ l : Fin N, ∫ ω, Y k ω * Y l ω ∂P :=
          Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hY_prod k l
      _ = ∑ k : Fin N, V := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_eq_single k (fun l _ hlk ↦ hcross hlk.symm) (by simp)]
          simpa only [← sq] using hvar k
      _ = (N : ℝ) * V := by simp
  rw [hsum]; field_simp [hNpos.ne']

/-- **MSE Advantage via Micro-Macro Variance Reduction**: $B^2 + V_{\mathrm{HMMT}}/N <
V_{\mathrm{MC}}/N$ implies strictly smaller MSE for HMMT than unbiased MC. -/
theorem hmmt_mse_lt_mc_of_variance_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {X_mc X_hmmt : Fin N → Ω → ℝ} {φExact φMacro mH V_mc V_hmmt : ℝ}
    (hXmc : ∀ k, MemLp (X_mc k) (ENNReal.ofReal 2) P) (hindMC : iIndepFun X_mc P)
    (hmeanMC : ∀ k, ∫ ω, X_mc k ω ∂P = φExact)
    (hvarMC : ∀ k, ∫ ω, (X_mc k ω - φExact) ^ 2 ∂P = V_mc)
    (hXH : ∀ k, MemLp (X_hmmt k) (ENNReal.ofReal 2) P) (hindH : iIndepFun X_hmmt P)
    (hmeanH : ∀ k, ∫ ω, X_hmmt k ω ∂P = mH)
    (hvarH : ∀ k, ∫ ω, (X_hmmt k ω - mH) ^ 2 ∂P = V_hmmt)
    (hred : (φExact - (φMacro + mH)) ^ 2 + V_hmmt / (N : ℝ) < V_mc / (N : ℝ)) :
    ∫ ω, (φExact - (φMacro + (N : ℝ)⁻¹ * ∑ k, X_hmmt k ω)) ^ 2 ∂P <
      ∫ ω, (φExact - (N : ℝ)⁻¹ * ∑ k, X_mc k ω) ^ 2 ∂P := by
  have hp2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  have hmc_mse := sampleAvg_mse_eq_div hN hXmc hindMC hmeanMC hvarMC
  have hh_var := sampleAvg_mse_eq_div hN hXH hindH hmeanH hvarH
  let Z : Ω → ℝ := fun ω ↦ mH - (N : ℝ)⁻¹ * ∑ k : Fin N, X_hmmt k ω
  have hsum_eq : (∑ k : Fin N, X_hmmt k) = fun ω ↦ ∑ k : Fin N, X_hmmt k ω := by ext ω; simp
  have hsum_lp : MemLp (fun ω ↦ ∑ k : Fin N, X_hmmt k ω) 2 P := by
    rw [← hp2, ← hsum_eq]; exact memLp_finsetSum' Finset.univ fun k _ ↦ hXH k
  have hZ_lp : MemLp Z 2 P := by
    rw [← hp2]; exact (memLp_const mH).sub (by rw [hp2]; exact hsum_lp.const_mul _)
  have hZ_int : Integrable Z P := hZ_lp.integrable (by norm_num)
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin N, X_hmmt k ω) P :=
      integrable_finsetSum _ fun k _ ↦ (hXH k).integrable (by norm_num)
    rw [integral_sub (integrable_const mH) (hsum_int.const_mul _), integral_const_mul,
      integral_finsetSum _ fun k _ ↦ (hXH k).integrable (by norm_num)]
    simp_rw [hmeanH]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [(Nat.cast_pos.mpr hN).ne']; ring
  let b : ℝ := φExact - (φMacro + mH)
  have h1 : Integrable (fun ω ↦ b ^ 2 + 2 * b * Z ω) P :=
    (integrable_const (b ^ 2)).add (hZ_int.const_mul (2 * b))
  have hdecomp : (fun ω ↦ (φExact - (φMacro + (N : ℝ)⁻¹ * ∑ k, X_hmmt k ω)) ^ 2) =
      fun ω ↦ (b ^ 2 + 2 * b * Z ω) + (Z ω) ^ 2 := by ext ω; dsimp only [b, Z]; ring
  rw [hmc_mse, hdecomp, integral_add h1 hZ_lp.integrable_sq,
    integral_add (integrable_const _) (hZ_int.const_mul _), integral_const_mul, hZ_mean,
    mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, hh_var]
  exact hred

end ResultsAnalysis

/-! ### 3. Signed Inflow Bridge and Non-$P_1$ Non-Vacuity Witnesses -/

section SupplementalWitnesses

/-- Exact match between `inflowFluxNeg` and the signed integral $-\int_0^{-1} \psi_{in}^-$. -/
theorem inflowFluxNeg_eq_neg_integral (ψInNeg : ℝ → ℝ) :
    inflowFluxNeg ψInNeg = -(∫ μ in (0 : ℝ)..(-1), ψInNeg μ) := by
  rw [inflowFluxNeg_def, intervalIntegral.integral_symm]

/-- Exact match between `inflowCurrentNeg` and the signed integral
$-\int_0^{-1} \mu\,\psi_{in}^-$. -/
theorem inflowCurrentNeg_eq_neg_integral (ψInNeg : ℝ → ℝ) :
    inflowCurrentNeg ψInNeg = -(∫ μ in (0 : ℝ)..(-1), μ * ψInNeg μ) := by
  rw [inflowCurrentNeg_def, intervalIntegral.integral_symm]

/-- Exact non-$P_1$ spatially varying transport solution $\psi(x, \mu) = 4 + (x - \mu)^2 + \mu^2$
on `[0, 1]` with $\Sigma_t = 1$, $\Sigma_s = 1/2$, and $q(x) = x^2 + 10/3$. -/
theorem nonP1Slab_isSlabTransportSolution :
    IsSlabTransportSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun x ↦ x ^ 2 + 10 / 3)
      (fun μ ↦ 4 + (-μ) ^ 2 + μ ^ 2) (fun μ ↦ 4 + (1 - μ) ^ 2 + μ ^ 2)
      (fun x μ ↦ 4 + (x - μ) ^ 2 + μ ^ 2) (fun x μ ↦ 2 * (x - μ)) := by
  refine ⟨one_pos, ?_, ?_, ?_, ?_, fun _ _ ↦ by ring, fun _ _ ↦ rfl⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ (4 : ℝ) + (p.1 - p.2) ^ 2 + p.2 ^ 2) := by fun_prop
    exact hc.continuousOn
  · have hc : Continuous (fun p : ℝ × ℝ ↦ (2 : ℝ) * (p.1 - p.2)) := by fun_prop
    exact hc.continuousOn
  · intro x _ μ _
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have htend : Tendsto (fun t : ℝ ↦ (t - μ) + (x - μ)) (𝓝[Set.Icc 0 1 \ {x}] x)
        (𝓝 (2 * (x - μ))) := by
      rw [show 2 * (x - μ) = (x - μ) + (x - μ) by ring]
      exact ((continuous_id.sub
        continuous_const).add continuous_const).continuousWithinAt.tendsto
    refine htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have htx : t - x ≠ 0 := sub_ne_zero.mpr ht.2
    rw [slope_def_field]; field_simp; ring
  · intro x _ μ _
    have hsf : scalarFlux (fun t μ' : ℝ ↦ 4 + (t - μ') ^ 2 + μ' ^ 2) x = 2 * x ^ 2 + 28 / 3 := by
      rw [scalarFlux_def, show (fun μ' : ℝ ↦ 4 + (x - μ') ^ 2 + μ' ^ 2) =
          fun μ' ↦ ((4 + x ^ 2) * (1 : ℝ) + (-2 * x) * μ') + 2 * μ' ^ 2 from by
        ext μ'; ring]
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (4 + x ^ 2) * (1 : ℝ)) volume (-1) 1 :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun μ' : ℝ ↦ (-2 * x) * μ') volume (-1) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun μ' : ℝ ↦ (2 : ℝ) * μ' ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_one_neg_one_one, integral_id_neg_one_one,
        integral_sq_neg_one_one]; ring
    rw [hsf]
    ring

/-- The non-$P_1$ transport solution `4 + (x - μ)^2 + μ^2` induces a genuine non-$P_1$ continuous
MMT solution with nonzero micro component (`δψ 0 0 = -2/3`), spatially varying Eddington factor
(`E 0 = 13/35 ≠ 1/3`, `E 1 = 31/85 ≠ 13/35`), and nontrivial current (`J x = -4/3 * x`). -/
theorem nonP1Slab_isSlabMMTSolution :
    let ψ : ℝ → ℝ → ℝ := fun x μ ↦ 4 + (x - μ) ^ 2 + μ ^ 2
    let ψx : ℝ → ℝ → ℝ := fun x μ ↦ 2 * (x - μ)
    let φ : ℝ → ℝ := scalarFlux ψ
    let φ' : ℝ → ℝ := scalarFlux ψx
    let J : ℝ → ℝ := particleCurrent ψ
    let J' : ℝ → ℝ := particleCurrent ψx
    let E : ℝ → ℝ := eddingtonFactor ψ
    let Eφ' : ℝ → ℝ := secondMoment ψx
    let C_L : ℝ := leftBoundaryFactor ψ
    let C_R : ℝ := rightBoundaryFactor ψ 1
    let δψ : ℝ → ℝ → ℝ := fun x μ ↦ ψ x μ - macroP1 φ J x μ
    let δψx : ℝ → ℝ → ℝ := fun x μ ↦ ψx x μ - macroP1 φ' J' x μ
    IsSlabMMTSolution (1 : ℝ) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun x ↦ x ^ 2 + 10 / 3)
      (fun μ ↦ 4 + (-μ) ^ 2 + μ ^ 2) (fun μ ↦ 4 + (1 - μ) ^ 2 + μ ^ 2)
      φ φ' J J' E Eφ' C_L C_R δψ δψx ∧
      δψ 0 0 ≠ 0 ∧ E 0 = 13 / 35 ∧ E 1 = 31 / 85 ∧ E 0 ≠ E 1 := by
  intro ψ ψx φ φ' J J' E Eφ' C_L C_R δψ δψx
  have htr := nonP1Slab_isSlabTransportSolution
  have hpos_pt : ∀ x μ : ℝ, (4 : ℝ) ≤ ψ x μ := fun x μ ↦ by
    dsimp only [ψ]; nlinarith [sq_nonneg (x - μ), sq_nonneg μ]
  have hφ_ne : ∀ x ∈ Icc (0 : ℝ) 1, scalarFlux ψ x ≠ 0 := fun x _ ↦ by
    have hge : (8 : ℝ) ≤ scalarFlux ψ x := by
      rw [scalarFlux_def, ← show ∫ _μ in (-1 : ℝ)..1, (4 : ℝ) = 8 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ x)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt x μ
    linarith
  have hL_ne : (∫ μ in (-1 : ℝ)..0, ψ 0 μ) ≠ 0 := by
    have hge : (4 : ℝ) ≤ ∫ μ in (-1 : ℝ)..0, ψ 0 μ := by
      rw [← show ∫ _μ in (-1 : ℝ)..0, (4 : ℝ) = 4 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ 0)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt 0 μ
    linarith
  have hR_ne : (∫ μ in (0 : ℝ)..1, ψ 1 μ) ≠ 0 := by
    have hge : (4 : ℝ) ≤ ∫ μ in (0 : ℝ)..1, ψ 1 μ := by
      rw [← show ∫ _μ in (0 : ℝ)..1, (4 : ℝ) = 4 by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous (ψ 1)).intervalIntegrable _ _) fun μ _ ↦ hpos_pt 1 μ
    linarith
  have hmmt := isSlabMMTSolution_of_isSlabTransportSolution htr hφ_ne hL_ne hR_ne
  have hφ_eq : ∀ x : ℝ, φ x = 2 * x ^ 2 + 28 / 3 := fun x ↦ by
    dsimp only [φ]
    rw [scalarFlux_def, show (fun μ : ℝ ↦ ψ x μ) =
        fun μ ↦ ((4 + x ^ 2) * (1 : ℝ) + (-2 * x) * μ) + 2 * μ ^ 2 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (4 + x ^ 2) * (1 : ℝ)) volume (-1) 1 :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (-2 * x) * μ) volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_one_neg_one_one, integral_id_neg_one_one,
      integral_sq_neg_one_one]; ring
  have hJ0_eq : J 0 = 0 := by
    dsimp only [J]
    rw [particleCurrent_def, show (fun μ : ℝ ↦ μ * ψ 0 μ) = fun μ ↦ 4 * μ + 2 * μ ^ 3 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun μ : ℝ ↦ (4 : ℝ) * μ) volume (-1) 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 3) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_neg_one_one, integral_cube_neg_one_one]
    norm_num
  have hsm_eq : ∀ x : ℝ, secondMoment ψ x = 2 / 3 * x ^ 2 + 52 / 15 := fun x ↦ by
    rw [secondMoment_def, show (fun μ : ℝ ↦ μ ^ 2 * ψ x μ) =
        fun μ ↦ ((4 + x ^ 2) * μ ^ 2 + (-2 * x) * μ ^ 3) + 2 * μ ^ 4 from by
      ext μ; dsimp only [ψ]; ring]
    have hi1 : IntervalIntegrable (fun μ : ℝ ↦ (4 + x ^ 2) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun μ : ℝ ↦ (-2 * x) * μ ^ 3) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun μ : ℝ ↦ (2 : ℝ) * μ ^ 4) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_cube_neg_one_one,
      integral_pow]; norm_num; ring
  have hE0 : E 0 = 13 / 35 := by
    dsimp only [E]
    rw [eddingtonFactor_def, hsm_eq 0, show scalarFlux ψ 0 = φ 0 from rfl, hφ_eq 0]; norm_num
  have hE1 : E 1 = 31 / 85 := by
    dsimp only [E]
    rw [eddingtonFactor_def, hsm_eq 1, show scalarFlux ψ 1 = φ 1 from rfl, hφ_eq 1]; norm_num
  have hδ00 : δψ 0 0 ≠ 0 := by
    dsimp only [δψ]; rw [macroP1_def, hφ_eq 0, hJ0_eq]; dsimp only [ψ]; norm_num
  exact ⟨hmmt, hδ00, hE0, hE1, by rw [hE0, hE1]; norm_num⟩

/-- Non-$P_1$ fixed point of `hmmtStep` with nonzero micro component
$\delta\psi(t, \mu) = \frac{1}{10}(1 - 3\mu^2)$, nonzero current $J = [-1/10, 1/10]$, and
non-isotropic Eddington closures ($E = 169/555$, $\bar E = 23/75$), jointly inhabiting every
hypothesis of `IsHMMTFixedPoint`, `IsDiscreteMicroSolution`, and
`hmmt_fixedPoint_transport_balance`. -/
theorem nonP1_hmmtStep_fixedPoint_and_balance :
    let x : Fin 2 → ℝ := ![0, 1]
    let σt : Fin 1 → ℝ := fun _ ↦ 1
    let σs : Fin 1 → ℝ := fun _ ↦ 0
    let q : Fin 1 → ℝ := fun _ ↦ 11 / 5
    let Φ : Fin 2 → ℝ := fun _ ↦ 37 / 20
    let ΦBar : Fin 1 → ℝ := fun _ ↦ 2
    let J : Fin 2 → ℝ := ![-(1 / 10), 1 / 10]
    let E : Fin 2 → ℝ := fun _ ↦ 169 / 555
    let EBar : Fin 1 → ℝ := fun _ ↦ 23 / 75
    let C_L : ℝ := -(39 / 80)
    let C_R : ℝ := 39 / 80
    let δψ : ℝ → ℝ → ℝ := fun _ μ ↦ (1 / 10 : ℝ) * (1 - 3 * μ ^ 2)
    let ψInPos : ℝ → ℝ := fun μ ↦ macroEdgeP1 Φ J 0 μ + δψ 0 μ
    let ψInNeg : ℝ → ℝ := fun μ ↦ macroEdgeP1 Φ J (Fin.last 1) μ + δψ 1 μ
    let hdx : ∀ i : Fin 1, 0 < cellWidth x i := fun i ↦ by
      fin_cases i; norm_num [cellWidth_def, x]
    let hσt : ∀ i : Fin 1, 0 < σt i := fun _ ↦ one_pos
    let hσs : ∀ i : Fin 1, σs i ≤ σt i := fun _ ↦ zero_le_one
    let hE : ∀ j : Fin 2, 0 < E j := fun _ ↦ by norm_num [E]
    let hEBar : ∀ i : Fin 1, 0 < EBar i := fun _ ↦ by norm_num [EBar]
    let hCL : C_L < 0 := by norm_num [C_L]
    let hCR : 0 < C_R := by norm_num [C_R]
    let microSolve : (Fin 1 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (ℝ → ℝ → ℝ) := fun _ _ _ ↦ δψ
    let res := hmmtStep x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    IsSlabMesh 1 x ∧
    res.cellFluxMacro = ΦBar ∧ res.edgeFluxMacro = Φ ∧ res.edgeCurrent = J ∧
    IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve ∧
    IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      ψInPos ψInNeg δψ (fun _ _ _ ↦ 0) ∧
    (particleCurrent δψ (x 0) = C_L * microEdgeMoment x δψ 0 0) ∧
    (particleCurrent δψ (x (Fin.last 1)) = C_R * microEdgeMoment x δψ 0 (Fin.last 1)) ∧
    δψ 0 0 ≠ 0 ∧ E 0 ≠ 1 / 3 := by
  intro x σt σs q Φ ΦBar J E EBar C_L C_R δψ ψInPos ψInNeg
    hdx hσt hσs hE hEBar hCL hCR microSolve res
  have hmesh : IsSlabMesh 1 x := ⟨le_rfl, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num [x], rfl, rfl⟩
  have hψInPos_eq : ∀ μ : ℝ, ψInPos μ = 41 / 40 - 3 / 20 * μ - 3 / 10 * μ ^ 2 := fun μ ↦ by
    dsimp only [ψInPos, δψ]; rw [macroEdgeP1_def]; norm_num [Φ, J]; ring
  have hψInNeg_eq : ∀ μ : ℝ, ψInNeg μ = 41 / 40 + 3 / 20 * μ - 3 / 10 * μ ^ 2 := fun μ ↦ by
    dsimp only [ψInNeg, δψ]; rw [macroEdgeP1_def]; norm_num [Φ, J]; ring
  have hφInPos : inflowFluxPos ψInPos = 17 / 20 := by
    rw [inflowFluxPos_def, show ψInPos = fun μ ↦ (41 / 40 : ℝ) * 1 + (-3 / 20 * μ - 3 / 10 * μ ^ 2)
      from by ext μ; rw [hψInPos_eq]; ring]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (41 / 40 : ℝ) * 1) volume 0 1 :=
      intervalIntegrable_const
    have h2a : IntervalIntegrable (fun μ : ℝ ↦ (-3 / 20 : ℝ) * μ) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2b : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 (h2a.sub h2b), intervalIntegral.integral_sub h2a h2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_one_zero_one, integral_id_zero_one,
      integral_pow]; norm_num
  have hjInPos : inflowCurrentPos ψInPos = 31 / 80 := by
    rw [inflowCurrentPos_def, show (fun μ : ℝ ↦ μ * ψInPos μ) =
        fun μ ↦ (41 / 40 : ℝ) * μ + (-3 / 20 * μ ^ 2 - 3 / 10 * μ ^ 3) from by
      ext μ; rw [hψInPos_eq]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (41 / 40 : ℝ) * μ) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2a : IntervalIntegrable (fun μ : ℝ ↦ (-3 / 20 : ℝ) * μ ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h2b : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 (h2a.sub h2b), intervalIntegral.integral_sub h2a h2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_zero_one, integral_pow, integral_pow]
    norm_num
  have hφInNeg : inflowFluxNeg ψInNeg = 17 / 20 := by
    rw [inflowFluxNeg_def, show ψInNeg = fun μ ↦ (41 / 40 : ℝ) * 1 + (3 / 20 * μ - 3 / 10 * μ ^ 2)
      from by ext μ; rw [hψInNeg_eq]; ring]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (41 / 40 : ℝ) * 1) volume (-1) 0 :=
      intervalIntegrable_const
    have h2a : IntervalIntegrable (fun μ : ℝ ↦ (3 / 20 : ℝ) * μ) volume (-1) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2b : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 0 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 (h2a.sub h2b), intervalIntegral.integral_sub h2a h2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_one_neg_one_zero, integral_id_neg_one_zero,
      integral_pow]; norm_num
  have hjInNeg : inflowCurrentNeg ψInNeg = -(31 / 80) := by
    rw [inflowCurrentNeg_def, show (fun μ : ℝ ↦ μ * ψInNeg μ) =
        fun μ ↦ (41 / 40 : ℝ) * μ + (3 / 20 * μ ^ 2 - 3 / 10 * μ ^ 3) from by
      ext μ; rw [hψInNeg_eq]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (41 / 40 : ℝ) * μ) volume (-1) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2a : IntervalIntegrable (fun μ : ℝ ↦ (3 / 20 : ℝ) * μ ^ 2) volume (-1) 0 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h2b : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 3) volume (-1) 0 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 (h2a.sub h2b), intervalIntegral.integral_sub h2a h2b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_neg_one_zero, integral_pow, integral_pow]
    norm_num
  have hloqd : IsDiscreteLOQDSolution x σt σs q EBar E C_L C_R
      (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) Φ J ΦBar := by
    rw [isDiscreteLOQDSolution_iff, hφInPos, hjInPos, hφInNeg, hjInNeg]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i; norm_num [cellWidth_def, x, σt, σs, q, ΦBar, J]
    · fin_cases i; norm_num [cellWidth_def, x, σt, EBar, E, Φ, ΦBar, J]
    · fin_cases i; norm_num [cellWidth_def, x, σt, EBar, E, Φ, ΦBar, J]
    · norm_num [C_L, Φ, J]
    · norm_num [C_R, Φ, J]
  have hres_eq := hmmtStep_eq_of_isDiscreteLOQDSolution x σt σs q (inflowFluxPos ψInPos)
    (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
    hdx hσt hσs hE hEBar hCL hCR microSolve hloqd
  have hm0e : ∀ j : Fin 2, microEdgeMoment x δψ 0 j = 0 := fun j ↦ by
    rw [microEdgeMoment_def, show (fun μ : ℝ ↦ μ ^ 0 * δψ (x j) μ) =
        fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from by ext μ; dsimp only [δψ]; ring]
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_neg_one_one, integral_sq_neg_one_one]; norm_num
  have hm2e : ∀ j : Fin 2, microEdgeMoment x δψ 2 j = -(4 / 75) := fun j ↦ by
    rw [microEdgeMoment_def, show (fun μ : ℝ ↦ μ ^ 2 * δψ (x j) μ) =
        fun μ ↦ (1 / 10 : ℝ) * μ ^ 2 - (3 / 10 : ℝ) * μ ^ 4 from by ext μ; dsimp only [δψ]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 4) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]; norm_num
  have hm0c : ∀ i : Fin 1, microCellMoment x δψ 0 i = 0 := fun i ↦ by
    rw [microCellMoment_zero, cellAverage_def, show scalarFlux δψ = fun _ ↦ (0 : ℝ) from by
      ext t; rw [scalarFlux_def, show δψ t = fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from
        by ext μ; dsimp only [δψ]; ring]
      have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_one_neg_one_one, integral_sq_neg_one_one]; norm_num,
      intervalIntegral.integral_zero, mul_zero]
  have hm2c : ∀ i : Fin 1, microCellMoment x δψ 2 i = -(4 / 75) := fun i ↦ by
    fin_cases i
    rw [microCellMoment_two, cellAverage_def, show secondMoment δψ = fun _ ↦ -(4 / 75 : ℝ) from by
      ext t; rw [secondMoment_def, show (fun μ ↦ μ ^ 2 * δψ t μ) =
          fun μ ↦ (1 / 10 : ℝ) * μ ^ 2 - (3 / 10 : ℝ) * μ ^ 4 from by ext μ; dsimp only [δψ]; ring]
      have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 4) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_sq_neg_one_one, integral_pow]; norm_num,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num [cellWidth_def, x]
  have hδ0L : ∫ μ in (-1 : ℝ)..0, δψ (x 0) μ = 0 := by
    rw [show δψ (x 0) = fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from by
      ext μ; dsimp only [δψ]; ring]
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume (-1) 0 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_neg_one_zero, integral_pow]; norm_num
  have hδ1L : ∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ = 1 / 40 := by
    rw [show (fun μ : ℝ ↦ μ * δψ (x 0) μ) = fun μ ↦ (1 / 10 : ℝ) * μ - (3 / 10 : ℝ) * μ ^ 3
      from by ext μ; dsimp only [δψ]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ) volume (-1) 0 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 3) volume (-1) 0 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_neg_one_zero, integral_pow]; norm_num
  have hδ0R : ∫ μ in (0 : ℝ)..1, δψ (x (Fin.last 1)) μ = 0 := by
    rw [show δψ (x (Fin.last 1)) = fun μ ↦ (1 / 10 : ℝ) * 1 - (3 / 10 : ℝ) * μ ^ 2 from by
      ext μ; dsimp only [δψ]; ring]
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one_zero_one, integral_pow]; norm_num
  have hδ1R : ∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last 1)) μ = -(1 / 40) := by
    rw [show (fun μ : ℝ ↦ μ * δψ (x (Fin.last 1)) μ) =
        fun μ ↦ (1 / 10 : ℝ) * μ - (3 / 10 : ℝ) * μ ^ 3 from by ext μ; dsimp only [δψ]; ring]
    have h1 : IntervalIntegrable (fun μ : ℝ ↦ (1 / 10 : ℝ) * μ) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun μ : ℝ ↦ (3 / 10 : ℝ) * μ ^ 3) volume 0 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id_zero_one, integral_pow]; norm_num
  have hfp : IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve := by
    rw [isHMMTFixedPoint_iff]; dsimp only; rw [hres_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; dsimp only [microSolve]
      rw [exactDiscreteEdgeEddington_def, hm0e j, hm2e j]; norm_num [Φ, E]
    · ext i; dsimp only [microSolve]
      rw [exactDiscreteCellEddington_def, hm0c i, hm2c i]; norm_num [ΦBar, EBar]
    · dsimp only [microSolve]
      rw [discreteLeftBoundaryFactor_def, hδ0L, hδ1L]; norm_num [Φ, J, C_L]
    · dsimp only [microSolve]
      rw [discreteRightBoundaryFactor_def, hδ0R, hδ1R]; norm_num [Φ, J, C_R]
  have hr_m : res.cellFluxMacro = ΦBar := by dsimp only [res]; rw [hres_eq]
  have hr_e : res.edgeFluxMacro = Φ := by dsimp only [res]; rw [hres_eq]
  have hr_j : res.edgeCurrent = J := by dsimp only [res]; rw [hres_eq]
  have hmicro : IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro
      res.edgeCurrent ψInPos ψInNeg δψ (fun _ _ _ ↦ 0) := by
    rw [isDiscreteMicroSolution_iff, hr_m, hr_e, hr_j]
    refine ⟨fun _ ↦ (by fun_prop : Continuous (Function.uncurry δψ)).continuousOn,
      fun _ ↦ continuousOn_const,
      fun i t _ μ _ ↦ (hasDerivWithinAt_const t _ (δψ 0 μ)).congr (fun _ _ ↦ rfl) rfl,
      fun i t _ μ _ ↦ ?_, fun μ _ ↦ ?_, fun μ _ ↦ ?_⟩
    · fin_cases i
      rw [discreteMicroSource_def, macroEdgeP1_def, macroEdgeP1_def, macroCellAvgP1_def]
      norm_num [cellWidth_def, x, σt, σs, q, ΦBar, Φ, J, δψ]; ring
    · rw [microBoundarySourcePos_def]; dsimp only [ψInPos]; ring
    · rw [microBoundarySourceNeg_def]; dsimp only [ψInNeg]; ring
  have hL_ne : (1 / 2 : ℝ) * res.edgeFluxMacro 0 - (3 / 4 : ℝ) * res.edgeCurrent 0 +
      (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) ≠ 0 := by
    rw [hr_e, hr_j, hδ0L]; norm_num [Φ, J]
  have hR_ne : (1 / 2 : ℝ) * res.edgeFluxMacro (Fin.last 1) +
      (3 / 4 : ℝ) * res.edgeCurrent (Fin.last 1) +
      (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last 1)) μ) ≠ 0 := by
    rw [hr_e, hr_j, hδ0R]; norm_num [Φ, J]
  have hbal := hmmt_fixedPoint_transport_balance hmesh hdx hσt hσs hE hEBar hCL hCR
    microSolve hfp (fun _ _ _ ↦ 0) hmicro hL_ne hR_ne
  exact ⟨hmesh, hr_m, hr_e, hr_j, hfp, hmicro, hbal.2.2.2.2.1, hbal.2.2.2.2.2.1,
    by norm_num [δψ], by norm_num [E]⟩

/-- **Non-vacuity convergence and variance-reduction witness** on `uniformTwoCellMesh` with
nontrivial symmetric Bernoulli micro perturbations `± 1/4` around exact flux `2`. -/
theorem exists_nonvacuous_hmmt_l2_convergence_witness :
    ∃ (P : Measure (Fin 4 → Bool)) (_ : IsProbabilityMeasure P)
      (X_hmmt X_mc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ),
      (∫ ω : Fin 4 → Bool, (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) *
          |2 - (2 + (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_hmmt k i ω)| ^ (2 : ℝ)) ∂P) ^ (1 / 2 : ℝ) ≤
        2 * (4 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (∑ i : Fin 2, (cellWidth uniformTwoCellMesh i / 2) * (1 / 4 : ℝ) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) ∧
      (∀ i : Fin 2,
        ∫ ω, (2 - (2 + (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_hmmt k i ω)) ^ 2 ∂P <
          ∫ ω, (2 - (4 : ℝ)⁻¹ * ∑ k : Fin 4, X_mc k i ω) ^ 2 ∂P) := by
  let μ0 : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let P : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ μ0)
  let s : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4 : ℝ)
  let t : Bool → ℝ := fun b ↦ if b then 3 else 1
  let X_hmmt : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ := fun k _ ω ↦ s (ω k)
  let X_mc : Fin 4 → Fin 2 → (Fin 4 → Bool) → ℝ := fun k _ ω ↦ t (ω k)
  have hXH_m : ∀ k i, Measurable (X_hmmt k i) :=
    fun k _ ↦ (measurable_of_finite s).comp (measurable_pi_apply k)
  have hXH_lp : ∀ i k, MemLp (X_hmmt k i) (ENNReal.ofReal 2) P := fun i k ↦
    MemLp.of_bound (hXH_m k i).aestronglyMeasurable (1 / 4) <| ae_of_all P fun ω ↦ by
      cases h : ω k <;> simp [X_hmmt, s, h]
  have hXmc_lp : ∀ i k, MemLp (X_mc k i) (ENNReal.ofReal 2) P := fun i k ↦
    MemLp.of_bound ((measurable_of_finite t).comp (measurable_pi_apply k)).aestronglyMeasurable 3 <|
      ae_of_all P fun ω ↦ by cases h : ω k <;> simp [X_mc, t, h]
  have hindH : ∀ i, iIndepFun (fun k ↦ X_hmmt k i) P :=
    fun _ ↦ iIndepFun_pi fun _ ↦ (measurable_of_finite s).aemeasurable
  have hindMC : ∀ i, iIndepFun (fun k ↦ X_mc k i) P :=
    fun _ ↦ iIndepFun_pi fun _ ↦ (measurable_of_finite t).aemeasurable
  have hmean_ev : ∀ (f : Bool → ℝ) (k : Fin 4),
      ∫ ω, f (ω k) ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := fun f k ↦ by
    rw [show ∫ ω, f (ω k) ∂P = ∫ b, f b ∂μ0 by
      rw [← (measurePreserving_eval (fun _ : Fin 4 ↦ μ0) k).map_eq,
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable], integral_bernoulliMeasure]
    simp only [smul_eq_mul]; change (1 / 2 : ℝ) * f true + (1 - 1 / 2 : ℝ) * f false = _; ring
  have hmeanH : ∀ i k, ∫ ω, X_hmmt k i ω ∂P = 0 := fun i k ↦ by
    rw [show (fun ω ↦ X_hmmt k i ω) = fun ω ↦ s (ω k) from rfl, hmean_ev]; simp [s]
  have hmeanMC : ∀ i k, ∫ ω, X_mc k i ω ∂P = 2 := fun i k ↦ by
    rw [show (fun ω ↦ X_mc k i ω) = fun ω ↦ t (ω k) from rfl, hmean_ev]; simp [t]; norm_num
  have hvarH : ∀ i k, ∫ ω, (X_hmmt k i ω - 0) ^ 2 ∂P = (1 / 16 : ℝ) := fun i k ↦ by
    rw [show (fun ω ↦ (X_hmmt k i ω - 0) ^ 2) = fun _ ↦ (1 / 16 : ℝ) by
      ext ω; cases h : ω k <;> simp [X_hmmt, s, h] <;> norm_num,
      integral_const, probReal_univ, one_smul]
  have hvarMC : ∀ i k, ∫ ω, (X_mc k i ω - 2) ^ 2 ∂P = 1 := fun i k ↦ by
    rw [show (fun ω ↦ (X_mc k i ω - 2) ^ 2) = fun _ ↦ (1 : ℝ) by
      ext ω; cases h : ω k <;> simp [X_mc, t, h] <;> norm_num,
      integral_const, probReal_univ, one_smul]
  have hbound : ∀ i k, (∫ ω, |X_hmmt k i ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) :=
    fun i k ↦ by
      simp_rw [Real.rpow_two, show (fun ω ↦ |X_hmmt k i ω| ^ 2) = fun _ ↦ (1 / 16 : ℝ) by
        ext ω; cases h : ω k <;> simp [X_hmmt, s, h] <;> norm_num,
        integral_const, probReal_univ, one_smul]; norm_num
  have hrate := hmmt_slabMesh_l2_convergence_rate isSlabMesh_uniformTwoCellMesh (0 : Fin 4)
    (φExact := fun _ ↦ 2) (φMacro := fun _ ↦ 2) (σ := fun _ ↦ (1 / 4 : ℝ)) (C₁ := 0) (Δx := 1)
    hXH_m hXH_lp hindH (fun i k ↦ by rw [hmeanH i k, hmeanH i 0]) hbound (by simp [hmeanH])
  simp only [zero_mul, zero_add, Nat.cast_ofNat] at hrate
  refine ⟨P, inferInstance, X_hmmt, X_mc, hrate, fun i ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using hmmt_mse_lt_mc_of_variance_reduction (P := P) (φMacro := 2)
    (mH := 0) (by norm_num : 0 < 4) (fun k ↦ hXmc_lp i k) (hindMC i) (hmeanMC i) (hvarMC i)
    (fun k ↦ hXH_lp i k) (hindH i) (hmeanH i) (hvarH i) (by norm_num)

end SupplementalWitnesses

end Papers.arxiv_2607_01346
