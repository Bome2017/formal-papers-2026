module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02791.LinearizedTrajectory

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Fundamental Matrices, Fréchet Differentiability & Complete Continuity of $D_u X$

Section 5 (`\label{sec:diff-tracking}`, `arXiv:2605.02791`), covering fundamental matrices
$M_u^\theta$ and $(M_u^\theta)^{-1}$, variation of constants, second-order trajectory perturbation
(`lem:traj_diff`), Fréchet differentiability (`prop:diff_Frechet`), and weak-to-strong continuity
of $D_u X^u$ (`lem:conv_fund_mat`, `prop:strong_conv_diff`), proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2605_02791
open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

private def negRightCompCLM_norm (n : ℕ) : (StateVec n →L[ℝ] StateVec n) →L[ℝ]
    ((StateVec n →L[ℝ] StateVec n) →L[ℝ] (StateVec n →L[ℝ] StateVec n)) :=
  (ContinuousLinearMap.compL ℝ (StateVec n →L[ℝ] StateVec n) (StateVec n →L[ℝ] StateVec n)
    (StateVec n →L[ℝ] StateVec n) (-ContinuousLinearMap.id ℝ (StateVec n →L[ℝ] StateVec n))).comp
    (ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n)).flip
private lemma norm_negRightCompCLM_le {n : ℕ} (A M : StateVec n →L[ℝ] StateVec n) :
    ‖negRightCompCLM_norm n A M‖ ≤ ‖A‖ * ‖M‖ := by
  simpa [negRightCompCLM_norm] using
    (ContinuousLinearMap.opNorm_comp_le M A).trans_eq (mul_comm _ _)


/-! ### 4. Fundamental Matrix $M_u^\theta$, Inverse $(M_u^\theta)^{-1}$, and Linearized CLMs -/
section FundamentalMatrixDefs
variable {Θ : Type*} {n k : ℕ}
/-- Fundamental matrix $M_u^\theta$ solving $M'(t) = A_u^\theta(t) M(t)$ with $M(0) = \mathrm{Id}$
(`eq:fund_matrix`). -/
def fundMat (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) : ℝ → (StateVec n →L[ℝ] StateVec n) :=
  let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn
      (fun s (M : StateVec n →L[ℝ] StateVec n) ↦ (linMatrix T F x₀ u θ s).comp M) 0 T ℓ then
    h.2.choose_spec.forwardSol (ContinuousLinearMap.id ℝ (StateVec n))
  else fun _ ↦ ContinuousLinearMap.id ℝ (StateVec n)
theorem fundMat_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) : fundMat T F x₀ u θ = (let _ := Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn
          (fun s (M : StateVec n →L[ℝ] StateVec n) ↦ (linMatrix T F x₀ u θ s).comp M) 0 T ℓ then
        h.2.choose_spec.forwardSol (ContinuousLinearMap.id ℝ (StateVec n))
      else fun _ ↦ ContinuousLinearMap.id ℝ (StateVec n)) := by rfl
/-- Inverse fundamental matrix $(M_u^\theta)^{-1}$ solving $N'(t) = -N(t) A_u^\theta(t)$ with
$N(0) = \mathrm{Id}$ (`eq:fund_matrix_inv`). -/
def fundMatInv (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) : ℝ → (StateVec n →L[ℝ] StateVec n) :=
  let _ := Classical.propDecidable
  if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn
      (fun s (N : StateVec n →L[ℝ] StateVec n) ↦ -(N.comp (linMatrix T F x₀ u θ s))) 0 T ℓ then
    h.2.choose_spec.forwardSol (ContinuousLinearMap.id ℝ (StateVec n))
  else fun _ ↦ ContinuousLinearMap.id ℝ (StateVec n)
theorem fundMatInv_def (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (u : ℝ → ControlVec k) (θ : Θ) : fundMatInv T F x₀ u θ = (let _ := Classical.propDecidable
      if h : 0 ≤ T ∧ ∃ ℓ, ODE.IsCaratheodoryLipschitzOn
          (fun s (N : StateVec n →L[ℝ] StateVec n) ↦ -(N.comp (linMatrix T F x₀ u θ s))) 0 T ℓ
      then h.2.choose_spec.forwardSol (ContinuousLinearMap.id ℝ (StateVec n))
      else fun _ ↦ ContinuousLinearMap.id ℝ (StateVec n)) := by rfl
@[simp, grind =] theorem fundMat_zero (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) :
    fundMat T F x₀ u θ 0 = ContinuousLinearMap.id ℝ (StateVec n) :=
  dite_forwardSol_zero (fundMat_def ..)
@[simp, grind =] theorem fundMatInv_zero (T : ℝ) (F : Fin k → StateVec n → Θ → StateVec n)
    (x₀ : Θ → StateVec n) (u : ℝ → ControlVec k) (θ : Θ) :
    fundMatInv T F x₀ u θ 0 = ContinuousLinearMap.id ℝ (StateVec n) :=
  dite_forwardSol_zero (fundMatInv_def ..)
private lemma isCaratheodoryLipschitzOn_fundMat {T L C L' : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) : ODE.IsCaratheodoryLipschitzOn
    (fun s (M : StateVec n →L[ℝ] StateVec n) ↦ (linMatrix T F x₀ u θ s).comp M) 0 T
    (fun t ↦ L * ∑ i : Fin k, |u t i|) := by
  let compL := ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n)
  simpa only [compL, ContinuousLinearMap.compL_apply, add_zero] using
    isCaratheodoryLipschitzOn_linOp hT hL x₀ hθ hu (A := fun s ↦ compL (linMatrix T F x₀ u θ s))
      (compL.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_linMatrix hT x₀ hθ hs hu))
      (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        (ContinuousLinearMap.opNorm_comp_le _)) integrableOn_zero
private lemma isCaratheodoryLipschitzOn_fundMatInv {T L C L' : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) {u : ℝ → ControlVec k}
    (hu : IntegrableOn u (Icc 0 T) volume) : ODE.IsCaratheodoryLipschitzOn
    (fun s (N : StateVec n →L[ℝ] StateVec n) ↦ -(N.comp (linMatrix T F x₀ u θ s))) 0 T
    (fun t ↦ L * ∑ i : Fin k, |u t i|) := by
  simpa only [negRightCompCLM_norm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, neg_apply,
    ContinuousLinearMap.id_apply, add_zero] using isCaratheodoryLipschitzOn_linOp hT hL x₀ hθ hu
      (A := fun s ↦ negRightCompCLM_norm n (linMatrix T F x₀ u θ s))
      ((negRightCompCLM_norm n).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_linMatrix hT x₀ hθ hs hu))
      (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_negRightCompCLM_le _))
      integrableOn_zero
section FundMatProps
variable {T L C L' q : ℝ} {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n} {θ : Θ}
private lemma fmProps (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    OdeProps (fun s (M : StateVec n →L[ℝ] StateVec n) ↦ (linMatrix T F x₀ u θ s).comp M) T
      (ContinuousLinearMap.id ℝ (StateVec n)) (fundMat T F x₀ u θ) :=
  dite_ode_props (isCaratheodoryLipschitzOn_fundMat hT hL x₀ hθ hs (integrableOn_control hq u))
    (dite_forwardSol_eqOn _ (fundMat_def ..))
private lemma fmiProps (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    OdeProps (fun s (N : StateVec n →L[ℝ] StateVec n) ↦ -(N.comp (linMatrix T F x₀ u θ s))) T
      (ContinuousLinearMap.id ℝ (StateVec n)) (fundMatInv T F x₀ u θ) :=
  dite_ode_props (isCaratheodoryLipschitzOn_fundMatInv hT hL x₀ hθ hs (integrableOn_control hq u))
    (dite_forwardSol_eqOn _ (fundMatInv_def ..))
theorem continuousOn_fundMat (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    ContinuousOn (fundMat T F x₀ u θ) (Icc 0 T) := (fmProps hT hL hθ hs hq u).1
theorem absolutelyContinuousOnInterval_fundMat (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u : ControlLp T k q) : AbsolutelyContinuousOnInterval (fundMat T F x₀ u θ) 0 T :=
  (fmProps hT hL hθ hs hq u).2.1
theorem fundMat_eq_add_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) : ∀ t ∈ Icc 0 T,
    fundMat T F x₀ u θ t = ContinuousLinearMap.id ℝ (StateVec n) + ∫ s in (0 : ℝ)..t,
      (linMatrix T F x₀ u θ s).comp (fundMat T F x₀ u θ s) := (fmProps hT hL hθ hs hq u).2.2.1
theorem ae_hasDerivAt_fundMat (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (fundMat T F x₀ u θ)
      ((linMatrix T F x₀ u θ t).comp (fundMat T F x₀ u θ t)) t :=
  (fmProps hT hL hθ hs hq u).2.2.2.1
theorem eqOn_fundMat_of_eq_add_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u : ControlLp T k q) {M : ℝ → StateVec n →L[ℝ] StateVec n} (hM : ContinuousOn M (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, M t = ContinuousLinearMap.id ℝ (StateVec n) +
      ∫ s in (0 : ℝ)..t, (linMatrix T F x₀ u θ s).comp (M s)) :
    EqOn M (fundMat T F x₀ u θ) (Icc 0 T) := (fmProps hT hL hθ hs hq u).2.2.2.2 M hM hsol
theorem continuousOn_fundMatInv (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    ContinuousOn (fundMatInv T F x₀ u θ) (Icc 0 T) := (fmiProps hT hL hθ hs hq u).1
theorem absolutelyContinuousOnInterval_fundMatInv (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u : ControlLp T k q) : AbsolutelyContinuousOnInterval (fundMatInv T F x₀ u θ) 0 T :=
  (fmiProps hT hL hθ hs hq u).2.1
theorem fundMatInv_eq_sub_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) : ∀ t ∈ Icc 0 T,
    fundMatInv T F x₀ u θ t = ContinuousLinearMap.id ℝ (StateVec n) - ∫ s in (0 : ℝ)..t,
      (fundMatInv T F x₀ u θ s).comp (linMatrix T F x₀ u θ s) := fun t ht ↦ by
  simpa only [intervalIntegral.integral_neg, ← sub_eq_add_neg] using
    (fmiProps hT hL hθ hs hq u).2.2.1 t ht
theorem ae_hasDerivAt_fundMatInv (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (fundMatInv T F x₀ u θ)
      (-((fundMatInv T F x₀ u θ t).comp (linMatrix T F x₀ u θ t))) t :=
  (fmiProps hT hL hθ hs hq u).2.2.2.1
theorem eqOn_fundMatInv_of_eq_sub_intervalIntegral (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u : ControlLp T k q) {N : ℝ → StateVec n →L[ℝ] StateVec n} (hN : ContinuousOn N (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, N t = ContinuousLinearMap.id ℝ (StateVec n) -
      ∫ s in (0 : ℝ)..t, (N s).comp (linMatrix T F x₀ u θ s)) :
    EqOn N (fundMatInv T F x₀ u θ) (Icc 0 T) :=
  (fmiProps hT hL hθ hs hq u).2.2.2.2 N hN fun t ht ↦ by
    rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]; exact hsol t ht
/-- Left-inverse identity $M_u^\theta(t)^{-1} M_u^\theta(t) = \mathrm{Id}$ for $t \in [0, T]$. -/
theorem fundMatInv_comp_fundMat (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fundMatInv T F x₀ u θ t).comp (fundMat T F x₀ u θ t) =
      ContinuousLinearMap.id ℝ (StateVec n) := by
  let M := fundMat T F x₀ u θ; let N := fundMatInv T F x₀ u θ
  have hP_ac : AbsolutelyContinuousOnInterval (fun s ↦ (N s).comp (M s)) 0 T :=
    ((absolutelyContinuousOnInterval_fundMatInv hT hL hθ hs hq u).prodMk
      (absolutelyContinuousOnInterval_fundMat hT hL hθ hs hq u)).comp_of_contDiffAt
      (φ := fun p : (StateVec n →L[ℝ] StateVec n) × (StateVec n →L[ℝ] StateVec n) ↦ p.1.comp p.2)
      fun _ _ ↦ (isBoundedBilinearMap_comp (E := StateVec n) (F := StateVec n)
        (G := StateVec n)).contDiff.contDiffAt
  have hP_der : ∀ᵐ s, s ∈ uIcc 0 T → HasDerivAt (fun r ↦ (N r).comp (M r)) 0 s := by
    rw [uIcc_of_le hT]; filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_fundMatInv hT hL hθ hs hq u), (ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_fundMat hT hL hθ hs hq u)] with s hNs hMs hsI
    exact ((hNs hsI).clm_comp (hMs hsI)).congr_deriv (by
      simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, neg_add_cancel])
  obtain ⟨_, hK⟩ := hP_ac.const_of_ae_hasDerivAt_zero hP_der
  rw [hK t (uIcc_of_le hT ▸ ht), ← hK 0 left_mem_uIcc]
  simp only [N, M, fundMatInv_zero, fundMat_zero, ContinuousLinearMap.id_comp]
/-- Right-inverse identity $M_u^\theta(t) M_u^\theta(t)^{-1} = \mathrm{Id}$ for $t \in [0, T]$. -/
theorem fundMat_comp_fundMatInv (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fundMat T F x₀ u θ t).comp (fundMatInv T F x₀ u θ t) =
      ContinuousLinearMap.id ℝ (StateVec n) :=
  ContinuousLinearMap.coe_inj.mp ((LinearMap.comp_eq_id_comm ℝ (StateVec n)).mp
    (congrArg ContinuousLinearMap.toLinearMap (fundMatInv_comp_fundMat hT hL hθ hs hq u ht)))
private lemma integrableOn_fundMatInv_linForcing (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u v : ControlLp T k q) : IntegrableOn (fun s ↦ fundMatInv T F x₀ u θ s
      (linForcing T F x₀ u v θ s)) (Icc 0 T) volume :=
  intOn_clm_apply (continuousOn_fundMatInv hT hL hθ hs hq u)
    (integrableOn_linForcing hT x₀ hθ (integrableOn_control hq u) (integrableOn_control hq v))
/-- Variation-of-constants representation of $y_{u,v}^\theta$ (`\label{eq:y_fund_matrix}`). -/
theorem pointwiseLinTraj_eq_fundMat_mul_integral (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u v : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) : pointwiseLinTraj T F x₀ u v θ t =
    fundMat T F x₀ u θ t (∫ s in (0 : ℝ)..t,
      fundMatInv T F x₀ u θ s (linForcing T F x₀ u v θ s)) := by
  let M := fundMat T F x₀ u θ; let N := fundMatInv T F x₀ u θ; let b := linForcing T F x₀ u v θ
  have hNb := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (integrableOn_fundMatInv_linForcing hT hL hθ hs hq u v)
  let y r := M r (∫ s in (0 : ℝ)..r, N s (b s))
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    ((absolutelyContinuousOnInterval_fundMat hT hL hθ hs hq u).prodMk
      (hNb.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).comp_of_contDiffAt
      (φ := fun p : (StateVec n →L[ℝ] StateVec n) × StateVec n ↦ p.1 p.2) fun _ _ ↦
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := StateVec n)
          (F := StateVec n)).contDiff.contDiffAt
  have hy_der : ∀ᵐ r ∂volume.restrict (Icc 0 T), HasDerivAt y
      (pointwiseLinRHS T F x₀ u v θ r (y r)) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_fundMat hT hL hθ hs hq u), hNb.ae_hasDerivAt_integral] with r hMr hIr hrI
    refine ((hMr hrI).clm_apply (hIr (uIcc_of_le hT ▸ hrI) 0 left_mem_uIcc)).congr_deriv ?_
    have hMN : M r (N r (b r)) = b r :=
      (congrArg (· (b r)) (fundMat_comp_fundMatInv hT hL hθ hs hq u hrI)).trans (by simp)
    dsimp only [y]; rw [hMN, pointwiseLinRHS_apply, ContinuousLinearMap.comp_apply, add_comm]
  have hy_sol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT ((isCaratheodoryLipschitzOn_pointwiseLinRHS hT hL x₀ hθ hs (integrableOn_control hq u)
      (integrableOn_control hq v)).integrableOn_comp (uIcc_of_le hT ▸ hy_ac.continuousOn))).mp
    ⟨hy_ac, hy_der⟩
  exact (eqOn_pointwiseLinTraj_of_eq_add_intervalIntegral hT hL hθ hs hq u v
    (uIcc_of_le hT ▸ hy_ac.continuousOn) (fun r hr ↦ by
      simpa only [show y 0 = 0 from by simp [y], zero_add] using hy_sol r hr) ht).symm
private lemma norm_opODE_le (hL : 0 ≤ L) (hq : 1 < q) (u : ControlLp T k q)
    {M : ℝ → StateVec n →L[ℝ] StateVec n}
    {f : ℝ → (StateVec n →L[ℝ] StateVec n) → (StateVec n →L[ℝ] StateVec n)}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T (fun t ↦ L * ∑ i : Fin k, |u t i|))
    (hf0 : ∀ t, f t 0 = 0) (hMc : ContinuousOn M (Icc 0 T))
    (hM0 : M 0 = ContinuousLinearMap.id ℝ (StateVec n))
    (hMs : ∀ t ∈ Icc 0 T, M t = M 0 + ∫ s in (0 : ℝ)..t, f s (M s)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖M t‖ ≤ Real.exp (L * controlCoordL1 T u) := by
  have hsub := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ 0) (x₂ := fun _ ↦ 0)
    hf hMc continuousOn_const (by simp [IntegrableOn]) hMs (fun _ _ ↦ by simp) t ht
  simp only [sub_zero, hf0, norm_zero, intervalIntegral.integral_zero, add_zero, hM0] at hsub
  exact (hsub.trans (mul_le_mul ContinuousLinearMap.norm_id_le (Real.exp_le_exp.mpr <|
    (intervalIntegral.integral_const_mul L _).symm ▸ mul_le_mul_of_nonneg_left
      (ii_coord_le hq u ht) hL) (Real.exp_nonneg _) zero_le_one)).trans_eq (one_mul _)
/-- Operator-norm bound $\|M_u^\theta(t)\| \le \exp(L \|u\|_{\ell^1, L^1})$
(`eq:bound_fund_mat`). -/
theorem norm_fundMat_le (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fundMat T F x₀ u θ t‖ ≤ Real.exp (L * controlCoordL1 T u) :=
  norm_opODE_le hL hq u (isCaratheodoryLipschitzOn_fundMat hT hL x₀ hθ hs
    (integrableOn_control hq u)) (fun _ ↦ by simp) (continuousOn_fundMat hT hL hθ hs hq u)
    (fundMat_zero T F x₀ u θ) (fun r hr ↦ (fundMat_zero T F x₀ u θ).symm ▸
      fundMat_eq_add_intervalIntegral hT hL hθ hs hq u r hr) ht
/-- Operator-norm bound $\|(M_u^\theta(t))^{-1}\| \le \exp(L \|u\|_{\ell^1, L^1})$
(`eq:bound_fund_mat`). -/
theorem norm_fundMatInv_le (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fundMatInv T F x₀ u θ t‖ ≤ Real.exp (L * controlCoordL1 T u) :=
  norm_opODE_le hL hq u (isCaratheodoryLipschitzOn_fundMatInv hT hL x₀ hθ hs
    (integrableOn_control hq u)) (fun _ ↦ by simp) (continuousOn_fundMatInv hT hL hθ hs hq u)
    (fundMatInv_zero T F x₀ u θ) (fun r hr ↦ by
      rw [fundMatInv_zero T F x₀ u θ, fundMatInv_eq_sub_intervalIntegral hT hL hθ hs hq u r hr,
        sub_eq_add_neg, ← intervalIntegral.integral_neg]) ht
theorem norm_fundMat_le_card (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fundMat T F x₀ u θ t‖ ≤ Real.exp (L * k * controlBochnerL1 T u) :=
  (norm_fundMat_le hT hL hθ hs hq u ht).trans <| Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_left (controlCoordL1_le_card_mul_controlBochnerL1
      (integrableOn_control hq u)) hL).trans_eq (mul_assoc L k _).symm
theorem norm_fundMatInv_le_card (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖fundMatInv T F x₀ u θ t‖ ≤ Real.exp (L * k * controlBochnerL1 T u) :=
  (norm_fundMatInv_le hT hL hθ hs hq u ht).trans <| Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_left (controlCoordL1_le_card_mul_controlBochnerL1
      (integrableOn_control hq u)) hL).trans_eq (mul_assoc L k _).symm
theorem pointwiseLinTraj_add (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v₁ v₂ : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) : pointwiseLinTraj T F x₀ u (v₁ + v₂ : ControlLp T k q) θ t =
    pointwiseLinTraj T F x₀ u v₁ θ t + pointwiseLinTraj T F x₀ u v₂ θ t := by
  rw [pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u _ ht,
    pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u v₁ ht,
    pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u v₂ ht, ← map_add,
    ← intervalIntegral.integral_add
      (iiIcc (integrableOn_fundMatInv_linForcing hT hL hθ hs hq u v₁) le_rfl ht.1 ht.2)
      (iiIcc (integrableOn_fundMatInv_linForcing hT hL hθ hs hq u v₂) le_rfl ht.1 ht.2)]
  refine congrArg _ <| intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (Lp.coeFn_add v₁ v₂))] with s hadd hs0
  have hco (i : Fin k) : ((v₁ + v₂ : ControlLp T k q) : ℝ → ControlVec k) s i =
      v₁ s i + v₂ s i := congrArg (fun z : ControlVec k ↦ z i) (hadd (uIoc_of_le ht.1 ▸ hs0))
  rw [← map_add]; congr 1; simp only [linForcing_apply, hco, add_smul, Finset.sum_add_distrib]
theorem pointwiseLinTraj_smul (hT : 0 ≤ T) (hL : 0 ≤ L) (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u : ControlLp T k q) (c : ℝ)
    (v : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pointwiseLinTraj T F x₀ u (c • v : ControlLp T k q) θ t =
      c • pointwiseLinTraj T F x₀ u v θ t := by
  rw [pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u _ ht,
    pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u v ht, ← map_smul,
    ← intervalIntegral.integral_smul]
  refine congrArg _ <| intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (Lp.coeFn_smul c v))] with s hsm hs0
  have hco (i : Fin k) : ((c • v : ControlLp T k q) : ℝ → ControlVec k) s i = c * v s i :=
    congrArg (fun z : ControlVec k ↦ z i) (hsm (uIoc_of_le ht.1 ▸ hs0))
  rw [← map_smul]; congr 1; simp only [linForcing_apply, hco, mul_smul, Finset.smul_sum]
end FundMatProps
section FundMatMeas
variable [MeasurableSpace Θ] {μ : Measure Θ} {T q : ℝ} {F : Fin k → StateVec n → Θ → StateVec n}
  {x₀ : Θ → StateVec n}
private lemma measurable_opODE_eval (hT : 0 ≤ T) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) (hx₀ : AEStronglyMeasurable x₀ μ) (hq : 1 < q)
    (u : ControlLp T k q) (Φ : (StateVec n →L[ℝ] StateVec n) →L[ℝ]
      ((StateVec n →L[ℝ] StateVec n) →L[ℝ] (StateVec n →L[ℝ] StateVec n)))
    (hΦ : ∀ A M, ‖Φ A M‖ ≤ ‖A‖ * ‖M‖) (sol : Θ → ℝ → (StateVec n →L[ℝ] StateVec n))
    (hsol : ∀ᵐ θ ∂μ, ContinuousOn (sol θ) (Icc 0 T) ∧ ∀ r ∈ Icc 0 T, sol θ r =
      ContinuousLinearMap.id ℝ (StateVec n) + ∫ s in (0 : ℝ)..r,
        ∑ i : Fin k, u s i • Φ (fderiv ℝ (fun x ↦ F i x θ)
          (pointwiseTraj T F x₀ u θ s)) (sol θ s))
    {t : ℝ} (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun θ ↦ sol θ t) μ := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  exact aestronglyMeasurable_linearODE_eval hT hq u 0 (fun _ ↦ ContinuousLinearMap.id ℝ _)
    aestronglyMeasurable_const (fun i θ s ↦ Φ (fderiv ℝ (fun x ↦ F i x θ)
      (pointwiseTraj T F x₀ u θ s))) (fun _ _ _ ↦ 0) L hL
    (hFLC.ae_goodFieldParam.mono fun _ hθ i s _ ↦ ContinuousLinearMap.opNorm_le_bound _ hL
      fun M ↦ (hΦ _ M).trans (mul_le_mul_of_nonneg_right (hθ.norm_fderiv_le hL i _)
        (norm_nonneg _)))
    ((hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam).mono fun _ ⟨hθ, hs⟩ i ↦
      Φ.continuous.comp_continuousOn
        ((((goodSmoothParam_iff.mp hs).1 i).continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_pointwiseTraj hT x₀ hθ hq u)))
    (fun i _ hs ↦ Φ.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_state_comp
      (G := fun x θ ↦ fderiv ℝ (fun y ↦ F i y θ) x)
      ((smoothFieldAssumptionsWith_iff.mp hFsL').2.2.1 i)
      (measurable_pointwiseTraj_eval hT hF hx₀ hq u hs)))
    (Eventually.of_forall fun _ _ ↦ continuousOn_const) (fun _ _ _ ↦ aestronglyMeasurable_const)
    sol (hsol.mono fun θ ⟨hc, heq⟩ ↦ ⟨hc, fun r hr ↦ by
      simpa only [smul_zero, Finset.sum_const_zero, add_zero] using heq r hr⟩) ht
theorem measurable_fundMat_eval (hT : 0 ≤ T) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) (hx₀ : AEStronglyMeasurable x₀ μ) (hq : 1 < q)
    (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun θ ↦ fundMat T F x₀ u θ t) μ := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  refine measurable_opODE_eval hT hF hFs hx₀ hq u
    (ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n))
    ContinuousLinearMap.opNorm_comp_le (fun θ r ↦ fundMat T F x₀ u θ r)
    ((hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam).mono fun θ ⟨hθ, hs⟩ ↦
      ⟨continuousOn_fundMat hT hL hθ hs hq u, fun r hr ↦ by
        rw [fundMat_eq_add_intervalIntegral hT hL hθ hs hq u r hr]; congr 1
        exact intervalIntegral.integral_congr fun s _ ↦ by ext x; simp [linMatrix_apply]⟩) ht
theorem measurable_fundMatInv_eval (hT : 0 ≤ T) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) (hx₀ : AEStronglyMeasurable x₀ μ) (hq : 1 < q)
    (u : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun θ ↦ fundMatInv T F x₀ u θ t) μ := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  refine measurable_opODE_eval hT hF hFs hx₀ hq u (negRightCompCLM_norm n)
    (norm_negRightCompCLM_le (n := n)) (fun θ r ↦ fundMatInv T F x₀ u θ r)
    ((hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam).mono fun θ ⟨hθ, hs⟩ ↦
      ⟨continuousOn_fundMatInv hT hL hθ hs hq u, fun r hr ↦ by
        rw [fundMatInv_eq_sub_intervalIntegral hT hL hθ hs hq u r hr, sub_eq_add_neg,
          ← intervalIntegral.integral_neg]; congr 1
        exact intervalIntegral.integral_congr fun s _ ↦ by
          ext x; simp [negRightCompCLM_norm, linMatrix_apply, map_sum, Finset.sum_neg_distrib]⟩) ht
end FundMatMeas
section EnsembleLinearity
variable [MeasurableSpace Θ] {μ : Measure Θ} {T q p₀ : ℝ}
  {F : Fin k → StateVec n → Θ → StateVec n}
private lemma toLpOrZero_fderiv_add
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (i : Fin k)
    (X Y₁ Y₂ : EnsembleLp Θ μ n p₀) :
    toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) ((Y₁ + Y₂) θ)) =
      toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y₁ θ)) +
      toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y₂ θ)) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have h1 := memLp_fderiv_field_comp hFLC hFsL' i X Y₁
  have h2 := memLp_fderiv_field_comp hFLC hFsL' i X Y₂
  have h12 := memLp_fderiv_field_comp hFLC hFsL' i X (Y₁ + Y₂)
  rw [toLpOrZero_of_memLp h12, toLpOrZero_of_memLp h1, toLpOrZero_of_memLp h2]
  refine Lp.ext ?_
  filter_upwards [h12.coeFn_toLp, h1.coeFn_toLp, h2.coeFn_toLp, Lp.coeFn_add Y₁ Y₂,
    Lp.coeFn_add (h1.toLp _) (h2.toLp _)] with θ h12e h1e h2e ha1 ha2
  rw [h12e, ha1, ha2, Pi.add_apply, Pi.add_apply, map_add, h1e, h2e]
private lemma toLpOrZero_fderiv_smul
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (i : Fin k) (c : ℝ)
    (X Y : EnsembleLp Θ μ n p₀) :
    toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) ((c • Y) θ)) =
      c • toLpOrZero (ENNReal.ofReal p₀) μ (fun θ ↦ fderiv ℝ (fun x ↦ F i x θ) (X θ) (Y θ)) := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  have h1 := memLp_fderiv_field_comp hFLC hFsL' i X Y
  have hc := memLp_fderiv_field_comp hFLC hFsL' i X (c • Y)
  rw [toLpOrZero_of_memLp hc, toLpOrZero_of_memLp h1]
  refine Lp.ext ?_
  filter_upwards [hc.coeFn_toLp, h1.coeFn_toLp, Lp.coeFn_smul c Y,
    Lp.coeFn_smul c (h1.toLp _)] with θ hce h1e hs1 hs2
  rw [hce, hs1, hs2, Pi.smul_apply, Pi.smul_apply, map_smul, h1e]
variable [IsProbabilityMeasure μ]
theorem ensembleLinTraj_add (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u v₁ v₂ : ControlLp T k q) : ensembleLinTraj T μ p₀ F x₀ u (v₁ + v₂ : ControlLp T k q) =
    ensembleLinTraj T μ p₀ F x₀ u v₁ + ensembleLinTraj T μ p₀ F x₀ u v₂ := by
  let Y₁ := ensembleLinTraj T μ p₀ F x₀ u v₁; let Y₂ := ensembleLinTraj T μ p₀ F x₀ u v₂
  obtain ⟨_, _, hf1⟩ := (isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v₁
    ).exists_isCaratheodoryLipschitzOn hT hq.le
  obtain ⟨_, _, hf2⟩ := (isLqLipschitz_ensembleLinField (p₀ := p₀) hF hFs x₀ u v₂
    ).exists_isCaratheodoryLipschitzOn hT hq.le
  refine (ensembleLinTraj_unique hT hq hF hFs (Y := Y₁ + Y₂) fun t ↦ ?_).symm
  rw [ContinuousMap.add_apply, ensembleLinTraj_eq_add_intervalIntegral hT hq hF hFs x₀ u v₁ t,
    ensembleLinTraj_eq_add_intervalIntegral hT hq hF hFs x₀ u v₂ t, ← intervalIntegral.integral_add
      (iiIcc (hf1.integrableOn_comp (continuousOn_extendZeroIcc hT Y₁)) le_rfl t.2.1 t.2.2)
      (iiIcc (hf2.integrableOn_comp (continuousOn_extendZeroIcc hT Y₂)) le_rfl t.2.1 t.2.2)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) (Lp.coeFn_add v₁ v₂))] with s hadd hs0
  have hco (i : Fin k) : ((v₁ + v₂ : ControlLp T k q) : ℝ → ControlVec k) s i =
      v₁ s i + v₂ s i := congrArg (fun z : ControlVec k ↦ z i) (hadd (uIoc_of_le t.2.1 ▸ hs0))
  simp only [ensembleLinField_apply, extendZeroIcc_add, toLpOrZero_fderiv_add hF hFs, hco,
    add_smul, smul_add, Finset.sum_add_distrib]; abel
theorem ensembleLinTraj_smul (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n)
    (u : ControlLp T k q) (c : ℝ) (v : ControlLp T k q) :
    ensembleLinTraj T μ p₀ F x₀ u (c • v : ControlLp T k q) =
      c • ensembleLinTraj T μ p₀ F x₀ u v := by
  let Y := ensembleLinTraj T μ p₀ F x₀ u v
  refine (ensembleLinTraj_unique hT hq hF hFs (Y := c • Y) fun t ↦ ?_).symm
  rw [ContinuousMap.smul_apply, ensembleLinTraj_eq_add_intervalIntegral hT hq hF hFs x₀ u v t,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)) (Lp.coeFn_smul c v))] with s hsm hs0
  have hco (i : Fin k) : ((c • v : ControlLp T k q) : ℝ → ControlVec k) s i = c * v s i :=
    congrArg (fun z : ControlVec k ↦ z i) (hsm (uIoc_of_le t.2.1 ▸ hs0))
  dsimp only [Y]; simp only [ensembleLinField_apply, extendZeroIcc_smul,
    toLpOrZero_fderiv_smul hF hFs, hco, mul_smul, smul_add, Finset.smul_sum, smul_comm (u s _) c]
theorem norm_ensembleLinTraj_le {L C L' : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    (hF : FieldAssumptionsWith F μ L C) (hFs : SmoothFieldAssumptionsWith F μ L')
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀) (u v : ControlLp T k q) :
    ‖ensembleLinTraj T μ p₀ F x₀ u v‖ ≤ (C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C *
      controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u)
      * (Real.sqrt k * T ^ (1 - 1 / q) * ‖v‖) := by
  rcases initialDataAssumption_iff.mp hx₀ with ⟨_, hx₀_mem⟩
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  have hC := (fieldAssumptionsWith_iff.mp hF).2.1.le
  set U := controlCoordL1 T u; set V := controlCoordL1 T v; set E₁ := Real.exp (L * U)
  have hU0 := controlCoordL1_nonneg T u; have hV0 := controlCoordL1_nonneg T v
  have hE1 : 0 ≤ E₁ := Real.exp_nonneg _
  let c₀ := (C + L * C * U * E₁) * E₁ * V; let c₁ := L * E₁ * E₁ * V
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  let dom θ := c₀ + c₁ * ‖x₀ θ‖
  have hdom : MemLp dom (ENNReal.ofReal p₀) μ := (memLp_const c₀).add (hx₀_mem.norm.const_mul c₁)
  have hc0_le : ‖(memLp_const (μ := μ) (p := ENNReal.ofReal p₀) c₀).toLp (fun _ ↦ c₀)‖ ≤ c₀ := by
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| (eLpNorm_le_of_ae_bound
      (memLp_const (p := ENNReal.ofReal p₀) c₀).aestronglyMeasurable (Eventually.of_forall fun _ ↦
        (Real.norm_of_nonneg hc₀).le)).trans_eq (by simp)).trans_eq (ENNReal.toReal_ofReal hc₀)
  have hdom_norm : ‖hdom.toLp dom‖ ≤ (C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * U) *
      E₁) * E₁ * V := by
    rw [show hdom.toLp dom = (memLp_const (p := ENNReal.ofReal p₀) c₀).toLp (fun _ ↦ c₀) +
      c₁ • hx₀_mem.norm.toLp (fun θ ↦ ‖x₀ θ‖) from by
        rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]; rfl]
    refine (norm_add_le _ _).trans ((add_le_add hc0_le (by
      rw [norm_smul, Real.norm_of_nonneg hc₁, Lp.norm_toLp,
        eLpNorm_norm _ hx₀_mem.aestronglyMeasurable, ← Lp.norm_toLp x₀ hx₀_mem,
        ← toLpOrZero_of_memLp hx₀_mem])).trans_eq (by dsimp only [c₀, c₁]; ring))
  have hpt_le (t : Icc (0 : ℝ) T) : ‖ensembleLinTraj T μ p₀ F x₀ u v t‖ ≤ ‖hdom.toLp dom‖ := by
    have hae := coeFn_ensembleLinTraj_ae hT hq hF.fieldAssumptions hFs.smoothFieldAssumptions hx₀ u
      v t
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    refine (ENNReal.toReal_mono hdom.eLpNorm_ne_top (eLpNorm_mono_ae
      ((Lp.aestronglyMeasurable _).congr hae) ((hF.ae_goodFieldParam.and
      hFs.ae_goodSmoothParam).mono fun θ ⟨hθ, hs⟩ ↦ ?_))).trans_eq (Lp.norm_toLp _ _).symm
    rw [Real.norm_of_nonneg (by dsimp [dom]; positivity)]
    exact (norm_pointwiseLinTraj_le hT hL hθ hs hq u v t.2).trans_eq (by dsimp [dom, c₀, c₁]; ring)
  have hpref_nn : 0 ≤ (C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * U) * E₁) * E₁ := by
    positivity
  exact (ContinuousMap.norm_le _ (mul_nonneg hpref_nn (by positivity))).mpr fun t ↦
    (hpt_le t).trans (hdom_norm.trans (mul_le_mul_of_nonneg_left
      ((controlCoordL1_le_Umax hT hq (le_rfl (a := ‖v‖))).trans_eq (mul_assoc _ _ _).symm)
      hpref_nn))
end EnsembleLinearity
section EnsembleCLM
variable [MeasurableSpace Θ]
/-- Continuous linear map $v \mapsto Y^{u,v}$ into $C^0([0, T], L^{p_0}_\mu)$ (`rmk:linear_Y`). -/
def ensembleLinTrajCLMP0 (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] (p₀ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u : ControlLp T k q) : ControlLp T k q →L[ℝ] C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₀) :=
  let L := (fieldAssumptions_iff.mp hF).choose
  let C := (fieldAssumptions_iff.mp hF).choose_spec.choose
  LinearMap.mkContinuous
    { toFun := fun v : ControlLp T k q ↦ ensembleLinTraj T μ p₀ F x₀ u v
      map_add' := fun v₁ v₂ ↦ ensembleLinTraj_add hT hq hF hFs x₀ u v₁ v₂
      map_smul' := fun c v ↦ ensembleLinTraj_smul hT hq hF hFs x₀ u c v }
    ((C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * controlCoordL1 T u) *
      Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u) *
      (Real.sqrt k * T ^ (1 - 1 / q)))
    (fun v : ControlLp T k q ↦ (norm_ensembleLinTraj_le hT hq
      (fieldAssumptions_iff.mp hF).choose_spec.choose_spec
      (smoothFieldAssumptions_iff.mp hFs).choose_spec hx₀ u v).trans_eq (by ring))
theorem ensembleLinTrajCLMP0_def (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] (p₀ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u : ControlLp T k q) : ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF hFs hx₀ u =
    let L := (fieldAssumptions_iff.mp hF).choose
    let C := (fieldAssumptions_iff.mp hF).choose_spec.choose
    LinearMap.mkContinuous
      { toFun := fun v : ControlLp T k q ↦ ensembleLinTraj T μ p₀ F x₀ u v
        map_add' := fun v₁ v₂ ↦ ensembleLinTraj_add hT hq hF hFs x₀ u v₁ v₂
        map_smul' := fun c v ↦ ensembleLinTraj_smul hT hq hF hFs x₀ u c v }
      ((C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * controlCoordL1 T u) *
        Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u) *
        (Real.sqrt k * T ^ (1 - 1 / q)))
      (fun v : ControlLp T k q ↦ (norm_ensembleLinTraj_le hT hq
        (fieldAssumptions_iff.mp hF).choose_spec.choose_spec
        (smoothFieldAssumptions_iff.mp hFs).choose_spec hx₀ u v).trans_eq (by ring)) := by rfl
@[simp, grind =] theorem ensembleLinTrajCLMP0_apply {T q : ℝ} (μ : Measure Θ)
    [IsProbabilityMeasure μ] {p₀ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u v : ControlLp T k q) :
    ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF hFs hx₀ u v = ensembleLinTraj T μ p₀ F x₀ u v :=
  by rfl
theorem norm_ensembleLinTrajCLMP0_le {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {p₀ L C L' : ℝ} (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptionsWith F μ L C) (hFs : SmoothFieldAssumptionsWith F μ L')
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀) (u : ControlLp T k q) :
    ‖ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF.fieldAssumptions hFs.smoothFieldAssumptions hx₀ u‖ ≤
      (C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * controlCoordL1 T u) *
        Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u) *
        (Real.sqrt k * T ^ (1 - 1 / q)) :=
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  have hC := (fieldAssumptionsWith_iff.mp hF).2.1.le
  have hU0 := controlCoordL1_nonneg T u
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    simpa only [ensembleLinTrajCLMP0_apply] using
      (norm_ensembleLinTraj_le hT hq hF hFs hx₀ u v).trans_eq (by ring)
/-- Linearized control-to-state CLM $D_u X^u \in \mathcal{L}(L^q, C^0([0, T], L^{p_1}_\mu))$
(`rmk:linear_Y`, `prop:diff_Frechet`). -/
def ensembleLinTrajCLM (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] (p₀ p₁ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u : ControlLp T k q) : ControlLp T k q →L[ℝ] C(Icc (0 : ℝ) T, EnsembleLp Θ μ n p₁) :=
  let L0 := ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF hFs hx₀ u
  LinearMap.mkContinuous
    { toFun := fun v : ControlLp T k q ↦ ⟨fun t ↦ ensembleLpInclusion hp₁ hp₁₀ (L0 v t),
        (ensembleLpInclusion hp₁ hp₁₀).continuous.comp (L0 v).continuous⟩
      map_add' := fun v₁ v₂ ↦ ContinuousMap.ext fun t ↦ by simp [map_add]
      map_smul' := fun c v ↦ ContinuousMap.ext fun t ↦ by simp [map_smul] }
    ‖L0‖ fun v : ControlLp T k q ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L0)
      (norm_nonneg v))).mpr fun t ↦ (((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_ensembleLpInclusion_le hp₁ hp₁₀) (norm_nonneg _)))
          |>.trans_eq (one_mul _)).trans
        ((ContinuousMap.norm_coe_le_norm (L0 v) t).trans (L0.le_opNorm v))
theorem ensembleLinTrajCLM_def (T q : ℝ) (μ : Measure Θ) [IsProbabilityMeasure μ] (p₀ p₁ : ℝ)
    (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)]
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u : ControlLp T k q) : ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u =
    let L0 := ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF hFs hx₀ u
    LinearMap.mkContinuous
      { toFun := fun v : ControlLp T k q ↦ ⟨fun t ↦ ensembleLpInclusion hp₁ hp₁₀ (L0 v t),
          (ensembleLpInclusion hp₁ hp₁₀).continuous.comp (L0 v).continuous⟩
        map_add' := fun v₁ v₂ ↦ ContinuousMap.ext fun t ↦ by simp [map_add]
        map_smul' := fun c v ↦ ContinuousMap.ext fun t ↦ by simp [map_smul] }
      ‖L0‖ fun v : ControlLp T k q ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L0)
        (norm_nonneg v))).mpr fun t ↦ (((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_ensembleLpInclusion_le hp₁ hp₁₀)
            (norm_nonneg _))).trans_eq (one_mul _)).trans
          ((ContinuousMap.norm_coe_le_norm (L0 v) t).trans (L0.le_opNorm v)) := by rfl
@[simp, grind =] theorem ensembleLinTrajCLM_apply {T q : ℝ} (μ : Measure Θ)
    [IsProbabilityMeasure μ] {p₀ p₁ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    [Fact (1 ≤ ENNReal.ofReal p₁)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u v : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u v t =
      ensembleLpInclusion hp₁ hp₁₀ (ensembleLinTraj T μ p₀ F x₀ u v t) := by rfl
theorem coeFn_ensembleLinTrajCLM_ae {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {p₀ p₁ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    (u v : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u v t : Θ → StateVec n) =ᵐ[μ]
      fun θ ↦ pointwiseLinTraj T F x₀ u v θ t.1 :=
  (coeFn_ensembleLpInclusion hp₁ hp₁₀ _).trans (coeFn_ensembleLinTraj_ae hT hq hF hFs hx₀ u v t)
theorem norm_ensembleLinTrajCLM_le {T q : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {p₀ p₁ L C L' : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptionsWith F μ L C)
    (hFs : SmoothFieldAssumptionsWith F μ L') {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u : ControlLp T k q) :
    ‖ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF.fieldAssumptions
      hFs.smoothFieldAssumptions hx₀ u‖ ≤
      (C + L * (‖toLpOrZero (ENNReal.ofReal p₀) μ x₀‖ + C * controlCoordL1 T u) *
        Real.exp (L * controlCoordL1 T u)) * Real.exp (L * controlCoordL1 T u) *
        (Real.sqrt k * T ^ (1 - 1 / q)) := by
  let L0 := ensembleLinTrajCLMP0 T q μ p₀ hT hq F hF.fieldAssumptions hFs.smoothFieldAssumptions hx₀
    u
  rw [ensembleLinTrajCLM_def]
  exact (LinearMap.mkContinuous_norm_le _ (norm_nonneg L0) _).trans
    (norm_ensembleLinTrajCLMP0_le hT hq hF hFs hx₀ u)
end EnsembleCLM
end FundamentalMatrixDefs

/-! ### 5. Pointwise Second-Order Perturbation (`lem:traj_diff`) & Fréchet Differentiability -/
section FrechetDifferentiability
/-- Repaired second-order Grönwall remainder coefficient $\kappa_u(\theta)$
(`lem:traj_diff`, `eq:def_kappa`). -/
def trajDiffRemainder (L C L' x₀Norm U V : ℝ) : ℝ :=
  ((L' / 2) * (C + L * (x₀Norm + C * U)) ^ 2 * Real.exp (4 * L * U + 2 * L * V) * U +
    L * (C + L * (x₀Norm + C * U)) * Real.exp (2 * L * U + L * V)) * Real.exp (L * U)
theorem trajDiffRemainder_def (L C L' x₀Norm U V : ℝ) : trajDiffRemainder L C L' x₀Norm U V =
    ((L' / 2) * (C + L * (x₀Norm + C * U)) ^ 2 * Real.exp (4 * L * U + 2 * L * V) * U +
      L * (C + L * (x₀Norm + C * U)) * Real.exp (2 * L * U + L * V)) * Real.exp (L * U) := by rfl
@[simp, grind =] theorem trajDiffRemainder_apply (L C L' x₀Norm U V : ℝ) :
    trajDiffRemainder L C L' x₀Norm U V = ((L' / 2) * (C + L * (x₀Norm + C * U)) ^ 2 *
      Real.exp (4 * L * U + 2 * L * V) * U + L * (C + L * (x₀Norm + C * U)) *
        Real.exp (2 * L * U + L * V)) * Real.exp (L * U) := by rfl
/-- Repaired pointwise second-order Taylor remainder estimate (`lem:traj_diff`). -/
theorem norm_pointwiseTraj_add_sub_sub_lin_le {Θ : Type*} {n k : ℕ} {T q L C L' : ℝ}
    {F : Fin k → StateVec n → Θ → StateVec n} {x₀ : Θ → StateVec n} {θ : Θ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hC : 0 ≤ C) (hL' : 0 ≤ L') (hθ : GoodFieldParam F L C θ)
    (hs : GoodSmoothParam F L' θ) (hq : 1 < q) (u v : ControlLp T k q) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ‖pointwiseTraj T F x₀ (u + v : ControlLp T k q) θ t - pointwiseTraj T F x₀ u θ t -
      pointwiseLinTraj T F x₀ u v θ t‖ ≤
    trajDiffRemainder L C L' ‖x₀ θ‖ (controlCoordL1 T u) (controlCoordL1 T v) *
      (controlCoordL1 T v) ^ 2 := by
  let w : ControlLp T k q := u + v; let xw := pointwiseTraj T F x₀ w θ
  let xu := pointwiseTraj T F x₀ u θ; let y := pointwiseLinTraj T F x₀ u v θ
  let ξ r := xw r - xu r - y r; set U := controlCoordL1 T u; set V := controlCoordL1 T v
  set A := C + L * (‖x₀ θ‖ + C * U); have hU := controlCoordL1_nonneg T u
  have hV := controlCoordL1_nonneg T v; have hA : 0 ≤ A := by positivity
  have hxw_c := continuousOn_pointwiseTraj hT x₀ hθ hq w
  have hxu_c := continuousOn_pointwiseTraj hT x₀ hθ hq u
  have hy_c := continuousOn_pointwiseLinTraj (x₀ := x₀) hT hL hθ hs hq u v
  have hk_int : IntegrableOn (fun s ↦ L * ∑ i : Fin k, |u s i|) (Icc 0 T) volume :=
    (integrableOn_control_coord hq u).const_mul L
  set M₀ := (L' / 2) * A ^ 2 * Real.exp (4 * L * U + 2 * L * V) * U +
    L * A * Real.exp (2 * L * U + L * V); have hM₀ : 0 ≤ M₀ := by positivity
  have hgr r (hr : r ∈ Icc 0 T) :
      ‖ξ r‖ ≤ M₀ * V ^ 2 + ∫ s in (0 : ℝ)..r, (L * ∑ i : Fin k, |u s i|) * ‖ξ s‖ := by
    have hiW := (isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq w)
      ).integrableOn_comp hxw_c
    have hiU := (isCaratheodoryLipschitzOn_pointwiseRHS hT hθ (integrableOn_control hq u)
      ).integrableOn_comp hxu_c
    have hiY := (isCaratheodoryLipschitzOn_pointwiseLinRHS hT hL x₀ hθ hs
      (integrableOn_control hq u) (integrableOn_control hq v)).integrableOn_comp hy_c
    have hξ_eq : ξ r = ∫ s in (0 : ℝ)..r, (pointwiseRHS F w θ s (xw s) -
        pointwiseRHS F u θ s (xu s) - pointwiseLinRHS T F x₀ u v θ s (y s)) := by
      dsimp only [ξ, xw, xu, y]
      rw [pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq w r hr,
        pointwiseTraj_eq_add_intervalIntegral hT x₀ hθ hq u r hr,
        pointwiseLinTraj_eq_add_intervalIntegral hT hL hθ hs hq u v r hr, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (iiIcc hiW le_rfl hr.1 hr.2) (iiIcc hiU le_rfl hr.1 hr.2),
        ← intervalIntegral.integral_sub (iiIcc (show IntegrableOn (fun s ↦
          pointwiseRHS F w θ s (xw s) - pointwiseRHS F u θ s (xu s)) (Icc 0 T) volume from
          hiW.sub hiU) le_rfl hr.1 hr.2) (iiIcc hiY le_rfl hr.1 hr.2)]
    let c1 := L' / 2 * A ^ 2 * Real.exp (4 * L * U + 2 * L * V) * V ^ 2
    let c2 := L * A * Real.exp (2 * L * U + L * V) * V
    have hpt : ∀ᵐ s, s ∈ Ioc 0 r → ‖pointwiseRHS F w θ s (xw s) - pointwiseRHS F u θ s (xu s) -
        pointwiseLinRHS T F x₀ u v θ s (y s)‖ ≤
        c1 * ∑ i : Fin k, |u s i| + c2 * ∑ i : Fin k, |v s i| +
          (L * ∑ i : Fin k, |u s i|) * ‖ξ s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)) (Lp.coeFn_add u v))]
        with s hw_ae hsI
      have hco (i : Fin k) : (w : ℝ → ControlVec k) s i = u s i + v s i :=
        congrArg (fun z : ControlVec k ↦ z i) (hw_ae hsI)
      have hsplit : pointwiseRHS F w θ s (xw s) - pointwiseRHS F u θ s (xu s) -
          pointwiseLinRHS T F x₀ u v θ s (y s) =
          (∑ i : Fin k, u s i • (F i (xw s) θ - F i (xu s) θ -
            fderiv ℝ (fun x ↦ F i x θ) (xu s) (xw s - xu s))) +
          (∑ i : Fin k, v s i • (F i (xw s) θ - F i (xu s) θ)) +
          ∑ i : Fin k, u s i • fderiv ℝ (fun x ↦ F i x θ) (xu s) (ξ s) := by
        simp only [pointwiseRHS_apply, pointwiseLinRHS_apply, linMatrix_apply, linForcing_apply,
          sum_apply, smul_apply, hco, ξ, map_sub, smul_sub, add_smul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by abel
      have hd := norm_pointwiseTraj_add_sub_le' hT x₀ hL hθ hq u v ⟨hsI.1.le, hsI.2.trans hr.2⟩
      have hd2 : ‖xw s - xu s‖ ^ 2 ≤ A ^ 2 * Real.exp (4 * L * U + 2 * L * V) * V ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq <| by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) *
            (2 * L * controlCoordL1 T u + L * controlCoordL1 T v) = 4 * L * U + 2 * L * V by
            dsimp [U, V]; ring]
      have h1 := norm_sum_smul_le Finset.univ (fun i ↦ u s i) _ (B := c1) fun i _ ↦
        (hs.norm_sub_sub_fderiv_le i (xu s) (xw s)).trans
          ((mul_le_mul_of_nonneg_left hd2 (by positivity)).trans_eq (by dsimp [c1]; ring))
      have h2 := norm_sum_smul_le Finset.univ (fun i ↦ v s i) _ (B := c2) fun i _ ↦
        (((goodFieldParam_iff.mp hθ).1 i (xw s) (xu s)).trans
          (mul_le_mul_of_nonneg_left hd hL)).trans_eq (by dsimp [c2]; ring)
      have h3 : ‖∑ i : Fin k, u s i • fderiv ℝ (fun x ↦ F i x θ) (xu s) (ξ s)‖ ≤
          (L * ∑ i : Fin k, |u s i|) * ‖ξ s‖ :=
        (norm_sum_smul_le Finset.univ (fun i ↦ u s i) _ (B := L * ‖ξ s‖) fun i _ ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hθ.norm_fderiv_le hL i _) (norm_nonneg _))).trans_eq (by ring)
      exact hsplit ▸ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3)
    have hsu := integrableOn_control_coord hq u; have hsv := integrableOn_control_coord hq v
    have hkc : IntegrableOn (fun s ↦ (L * ∑ i : Fin k, |u s i|) * ‖ξ s‖) (Icc 0 T) volume :=
      hk_int.mul_continuousOn ((hxw_c.sub hxu_c).sub hy_c).norm isCompact_Icc
    have hint_le := hξ_eq ▸ intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt
      (iiIcc (((hsu.const_mul c1).add (hsv.const_mul c2)).add hkc) le_rfl hr.1 hr.2)
    rw [intervalIntegral.integral_add (f := fun s ↦ c1 * ∑ i, |u s i| + c2 * ∑ i, |v s i|)
        (iiIcc ((hsu.const_mul c1).add (hsv.const_mul c2)) le_rfl hr.1 hr.2)
        (iiIcc hkc le_rfl hr.1 hr.2),
      intervalIntegral.integral_add (iiIcc (hsu.const_mul c1) le_rfl hr.1 hr.2)
        (iiIcc (hsv.const_mul c2) le_rfl hr.1 hr.2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    linarith [mul_le_mul_of_nonneg_left (ii_coord_le hq u hr) (by positivity : 0 ≤ c1),
      mul_le_mul_of_nonneg_left (ii_coord_le hq v hr) (by positivity : 0 ≤ c2),
      show c1 * U + c2 * V = M₀ * V ^ 2 from by dsimp only [c1, c2, M₀]; ring]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 ((hxw_c.sub hxu_c).sub hy_c).norm
    hk_int (Eventually.of_forall fun _ ↦ mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    hgr t ht
  exact (hgron.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((intervalIntegral.integral_const_mul L _).symm ▸ mul_le_mul_of_nonneg_left
      (ii_coord_le hq u ht) hL)) (by positivity))).trans_eq
    (by simp only [trajDiffRemainder_apply, M₀]; ring)
/-- Bounded-perturbation remainder $\kappa_u(\theta)$ for $\|v\|_{L^q} \le 1$ (`eq:def_kappa`). -/
def trajDiffBound (L C L' x₀Norm U Vmax : ℝ) : ℝ := trajDiffRemainder L C L' x₀Norm U Vmax
theorem trajDiffBound_def (L C L' x₀Norm U Vmax : ℝ) :
    trajDiffBound L C L' x₀Norm U Vmax = trajDiffRemainder L C L' x₀Norm U Vmax := by rfl
@[simp, grind =] theorem trajDiffBound_apply (L C L' x₀Norm U Vmax : ℝ) :
    trajDiffBound L C L' x₀Norm U Vmax = trajDiffRemainder L C L' x₀Norm U Vmax := by rfl
/-- Integrability loss $\kappa_u \in L^{p_0 / 2}_\mu$ (`rmk:loss_integrab`). -/
theorem memLp_trajDiffBound {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    {n : ℕ} {p₀ L C L' U Vmax : ℝ} (hp₀ : 2 ≤ p₀) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) :
    MemLp (fun θ ↦ trajDiffBound L C L' ‖x₀ θ‖ U Vmax) (ENNReal.ofReal (p₀ / 2)) μ := by
  have hx₀_mem := (initialDataAssumption_iff.mp hx₀).2
  have hsq : MemLp (fun θ ↦ ‖x₀ θ‖ ^ (2 : ℕ)) (ENNReal.ofReal (p₀ / 2)) μ := by
    change eLpNorm (fun θ ↦ ‖x₀ θ‖ ^ (2 : ℕ)) (ENNReal.ofReal (p₀ / 2)) μ < ⊤
    rw [show (fun θ ↦ ‖x₀ θ‖ ^ (2 : ℕ)) = (fun θ ↦ ‖x₀ θ‖ ^ (2 : ℝ)) from
        funext fun _ ↦ (Real.rpow_two _).symm,
      eLpNorm_norm_rpow x₀ hx₀_mem.aestronglyMeasurable zero_lt_two,
      ← ENNReal.ofReal_mul (by linarith), show (p₀ / 2) * 2 = p₀ by ring]
    exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hx₀_mem.eLpNorm_ne_top
  let E₁ := Real.exp (L * U); let E₂ := Real.exp (4 * L * U + 2 * L * Vmax)
  let E₃ := Real.exp (2 * L * U + L * Vmax); let D := C + L * C * U
  let c₂ := (L' / 2) * L ^ 2 * E₂ * U * E₁; let c₁ := (L' * L * D * E₂ * U + L ^ 2 * E₃) * E₁
  let c₀ := ((L' / 2) * D ^ 2 * E₂ * U + L * D * E₃) * E₁
  rw [show (fun θ ↦ trajDiffBound L C L' ‖x₀ θ‖ U Vmax) = fun θ ↦ c₂ * ‖x₀ θ‖ ^ (2 : ℕ) + c₁ *
      ‖x₀ θ‖ + c₀ from funext fun θ ↦ by
    simp only [trajDiffBound_apply, trajDiffRemainder_apply]
    dsimp [c₂, c₁, c₀, D, E₁, E₂, E₃]; ring]
  exact ((hsq.const_mul c₂).add ((hx₀_mem.norm.mono_exponent
    (ENNReal.ofReal_le_ofReal (by linarith))).const_mul c₁)).add (memLp_const c₀)
/-- Banach-space $C^0([0, T], L^{p_1}_\mu)$ second-order remainder bound (`eq:diff_Frechet`). -/
theorem norm_ensembleTrajLp1_add_sub_sub_lin_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {n k : ℕ} {T q p₀ p₁ L C L' : ℝ}
    (hT : 0 ≤ T) (hq : 1 < q) (hp₀ : 2 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₀ / 2)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptionsWith F μ L C)
    (hFs : SmoothFieldAssumptionsWith F μ L') {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u v : ControlLp T k q) (hv : ‖v‖ ≤ 1) :
    ‖ensembleTrajLp1 T μ hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F x₀
        (u + v : ControlLp T k q) -
      ensembleTrajLp1 T μ hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F x₀ u -
      ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F
        hF.fieldAssumptions hFs.smoothFieldAssumptions hx₀ u v‖ ≤
    ‖toLpOrZero (ENNReal.ofReal p₁) μ
      (fun θ ↦ trajDiffBound L C L' ‖x₀ θ‖ (controlCoordL1 T u) (Real.sqrt k * T ^ (1 - 1 / q)))‖
      * (controlCoordL1 T v) ^ 2 := by
  have hL := (fieldAssumptionsWith_iff.mp hF).1.le
  have hC := (fieldAssumptionsWith_iff.mp hF).2.1.le
  have hL' := (smoothFieldAssumptionsWith_iff.mp hFs).1.le
  let hp₁₀ : p₁ ≤ p₀ := hp₁₂.trans (by linarith); let Vmax := Real.sqrt k * T ^ (1 - 1 / q)
  let κ θ := trajDiffBound L C L' ‖x₀ θ‖ (controlCoordL1 T u) Vmax
  have hκ_mem : MemLp κ (ENNReal.ofReal p₁) μ :=
    (memLp_trajDiffBound hp₀ hx₀).mono_exponent (ENNReal.ofReal_le_ofReal hp₁₂)
  rcases hT.eq_or_lt with rfl | hTpos
  · refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr fun t ↦ ?_
    obtain rfl : t = ⟨0, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    simp [ensembleTraj_zero le_rfl, ensembleLinTraj_zero le_rfl]
  have hV_le : controlCoordL1 T v ≤ Vmax :=
    (controlCoordL1_le_Umax hTpos.le hq hv).trans_eq (by dsimp only [Vmax]; ring)
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (sq_nonneg _))).mpr fun t ↦ ?_
  let F₁ (w : ControlLp T k q) := ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ w
  let L₁ := ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF.fieldAssumptions
    hFs.smoothFieldAssumptions hx₀ u
  change ‖F₁ (u + v) t - F₁ u t - L₁ v t‖ ≤ ‖toLpOrZero (ENNReal.ofReal p₁) μ κ‖ *
    (controlCoordL1 T v) ^ 2
  rw [Lp.norm_def, toLpOrZero_of_memLp hκ_mem, Lp.norm_toLp]
  have hV0 := controlCoordL1_nonneg T v; have hU0 := controlCoordL1_nonneg T u
  have hae_le : ∀ᵐ θ ∂μ, ‖(F₁ (u + v) t - F₁ u t - L₁ v t : EnsembleLp Θ μ n p₁) θ‖ ≤
      (controlCoordL1 T v) ^ 2 * ‖κ θ‖ := by
    filter_upwards [Lp.coeFn_sub (F₁ (u + v) t - F₁ u t) (L₁ v t), Lp.coeFn_sub (F₁ (u + v) t)
      (F₁ u t), coeFn_ensembleTrajLp1_ae hTpos hq hp₁ hp₁₀ hF.fieldAssumptions hx₀ (u + v) t,
      coeFn_ensembleTrajLp1_ae hTpos hq hp₁ hp₁₀ hF.fieldAssumptions hx₀ u t,
      coeFn_ensembleLinTrajCLM_ae hT hq hp₁ hp₁₀ hF.fieldAssumptions hFs.smoothFieldAssumptions
        hx₀ u v t, hF.ae_goodFieldParam, hFs.ae_goodSmoothParam]
      with θ hs123 hs12 h1 h2 h3 hθ hs
    have hκ0 : 0 ≤ κ θ := by
      dsimp [κ]; rw [trajDiffBound_apply, trajDiffRemainder_apply]; positivity
    have hrem : trajDiffRemainder L C L' ‖x₀ θ‖ (controlCoordL1 T u) (controlCoordL1 T v) ≤ κ θ :=
      by dsimp [κ]; simp only [trajDiffBound_apply, trajDiffRemainder_apply]; gcongr
    rw [hs123, Pi.sub_apply, hs12, Pi.sub_apply, h1, h2, h3, Real.norm_of_nonneg hκ0]
    exact (norm_pointwiseTraj_add_sub_sub_lin_le hT hL hC hL' hθ hs hq u v t.2).trans
      ((mul_le_mul_of_nonneg_right hrem (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hmono : eLpNorm (F₁ (u + v) t - F₁ u t - L₁ v t : EnsembleLp Θ μ n p₁)
      (ENNReal.ofReal p₁) μ ≤ eLpNorm ((controlCoordL1 T v) ^ 2 • κ) (ENNReal.ofReal p₁) μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hae_le.mono fun θ hθ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _)] using hθ)
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (sq_nonneg _)] at hmono
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ_mem.eLpNorm_ne_top)
    hmono).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
/-- Fréchet differentiability of $u \mapsto X^u \in C^0([0, T], L^{p_1}_\mu)$
(`prop:diff_Frechet`). -/
theorem hasFDerivAt_ensembleTrajLp1 {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {n k : ℕ} {T q p₀ p₁ : ℝ}
    (hT : 0 ≤ T) (hq : 1 < q) (hp₀ : 2 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₀ / 2)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u : ControlLp T k q) :
    HasFDerivAt
      (fun u' : ControlLp T k q ↦
        ensembleTrajLp1 T μ hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F x₀ u')
      (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F hF
        hFs hx₀ u) u := by
  rcases fieldAssumptions_iff.mp hF with ⟨L, C, hFLC⟩
  rcases smoothFieldAssumptions_iff.mp hFs with ⟨L', hFsL'⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  let Cq := Real.sqrt k * T ^ (1 - 1 / q)
  let K_u := ‖toLpOrZero (ENNReal.ofReal p₁) μ
    (fun θ ↦ trajDiffBound L C L' ‖x₀ θ‖ (controlCoordL1 T u) Cq)‖ * Cq ^ 2
  have hKu0 : 0 ≤ K_u := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / (K_u + 1)), by positivity, fun {w} hw ↦ ?_⟩
  rw [dist_eq_norm] at hw
  have hmain := norm_ensembleTrajLp1_add_sub_sub_lin_le hT hq hp₀ hp₁ hp₁₂ hFLC hFsL' hx₀ u (w - u)
    (hw.trans_le (min_le_left _ _)).le
  rw [add_sub_cancel] at hmain
  have hV : (controlCoordL1 T (w - u)) ^ 2 ≤ Cq ^ 2 * ‖w - u‖ ^ 2 :=
    (pow_le_pow_left₀ (controlCoordL1_nonneg T (w - u)) ((controlCoordL1_le_Umax hT hq
      (le_rfl (a := ‖w - u‖))).trans_eq (mul_assoc _ _ _).symm) 2).trans_eq (mul_pow _ _ 2)
  refine hmain.trans ((mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans ?_)
  rw [show ‖toLpOrZero (ENNReal.ofReal p₁) μ (fun θ ↦ trajDiffBound L C L' ‖x₀ θ‖
      (controlCoordL1 T u) Cq)‖ * (Cq ^ 2 * ‖w - u‖ ^ 2) = (K_u * ‖w - u‖) * ‖w - u‖ from by
    dsimp [K_u]; ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hw.trans_le (min_le_right _ _)).le
    hKu0).trans (by
      rw [show K_u * (c / (K_u + 1)) = c * (K_u / (K_u + 1)) by ring]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hc.le
        ).trans_eq (mul_one c))) (norm_nonneg _)
end FrechetDifferentiability

/-! ### 6. Weak-to-Strong Continuity of Fundamental Matrices & Derivative
(`lem:conv_fund_mat`, `prop:strong_conv_diff`) -/
section WeakToStrongDerivative
private lemma tendsto_sSup_of_tendstoUniformlyOn {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) {f : ℕ → ℝ → E} {g : ℝ → E} (hf : TendstoUniformlyOn f g atTop (Icc 0 T)) :
    Tendsto (fun m ↦ sSup ((fun t ↦ ‖f m t - g t‖) '' Icc 0 T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg <| forall_mem_image.mpr fun _ _ ↦
    norm_nonneg _)]
  exact (csSup_le ((nonempty_Icc.mpr hT).image _) <| forall_mem_image.mpr fun t ht ↦
    (dist_eq_norm (f m t) (g t) ▸ dist_comm (g t) (f m t) ▸ hm t ht).le).trans_lt
    (half_lt_self hε)
private lemma denseSupNorm_sub_props {Θ E : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) {D : Set (Icc (0 : ℝ) T)} [Countable D]
    (hD : Dense D) {g : ℕ → Θ → ℝ → E} {gInf : Θ → ℝ → E} {B : Θ → ℝ}
    (hm : ∀ m, ∀ r ∈ Icc 0 T, AEStronglyMeasurable (fun θ ↦ g m θ r) μ)
    (hmi : ∀ r ∈ Icc 0 T, AEStronglyMeasurable (fun θ ↦ gInf θ r) μ)
    (hg : ∀ᵐ θ ∂μ, (∀ m, ContinuousOn (g m θ) (Icc 0 T)) ∧ ContinuousOn (gInf θ) (Icc 0 T) ∧
      (∀ m, ∀ r ∈ Icc 0 T, ‖g m θ r‖ ≤ B θ) ∧ (∀ r ∈ Icc 0 T, ‖gInf θ r‖ ≤ B θ) ∧
      Tendsto (fun m ↦ sSup ((fun r ↦ ‖g m θ r - gInf θ r‖) '' Icc 0 T)) atTop (𝓝 0)) :
    ∃ d : ℕ → Θ → ℝ, (∀ m, AEMeasurable (d m) μ) ∧ ∀ᵐ θ ∂μ,
      (∀ m, 0 ≤ d m θ ∧ d m θ ≤ 2 * B θ ∧ ∀ r ∈ Icc 0 T, ‖g m θ r - gInf θ r‖ ≤ d m θ) ∧
      Tendsto (fun m ↦ d m θ) atTop (𝓝 0) := by
  refine ⟨fun m θ ↦ (⨆ t : D, ‖g m θ t.1.1 - gInf θ t.1.1‖ₑ).toReal,
    fun m ↦ ENNReal.measurable_toReal.comp_aemeasurable <| AEMeasurable.iSup fun t ↦
      ((hm m t.1.1 t.1.2).sub (hmi t.1.1 t.1.2)).eNorm,
    hg.mono fun θ ⟨hgc, hgic, hgb, hgib, hlim⟩ ↦ ?_⟩
  have hB0 : 0 ≤ B θ := (norm_nonneg _).trans (hgib 0 (left_mem_Icc.mpr hT))
  have h2B m r (hr : r ∈ Icc 0 T) : ‖g m θ r - gInf θ r‖ ≤ 2 * B θ :=
    (norm_sub_le _ _).trans (by linarith [hgb m r hr, hgib r hr])
  have hsupr m M (hle : ∀ t ∈ Icc 0 T, ‖g m θ t - gInf θ t‖ ≤ M) :
      (⨆ t : D, ‖g m θ t.1.1 - gInf θ t.1.1‖ₑ) ≤ ENNReal.ofReal M :=
    iSup_le fun t ↦ (ofReal_norm (g m θ t.1.1 - gInf θ t.1.1)).symm ▸
      ENNReal.ofReal_le_ofReal (hle _ t.1.2)
  refine ⟨fun m ↦ ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      hsupr m _ (h2B m)).trans_eq (ENNReal.toReal_ofReal (by positivity)), fun r hr ↦ (isClosed_le
      (((hgc m).sub hgic).comp_continuous continuous_subtype_val Subtype.prop).norm
      continuous_const).closure_subset_iff.mpr (fun x hx ↦ ?_) (hD ⟨r, hr⟩)⟩,
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      <| hsupr m _ fun _ ht ↦ le_csSup (isCompact_Icc.image_of_continuousOn
        ((hgc m).sub hgic).norm).bddAbove (mem_image_of_mem _ ht)).trans_eq
      (ENNReal.toReal_ofReal (Real.sSup_nonneg <| forall_mem_image.mpr fun _ _ ↦ norm_nonneg _)))
      hlim⟩
  change ‖g m θ x.1 - gInf θ x.1‖ ≤ (⨆ t : D, ‖g m θ t.1.1 - gInf θ t.1.1‖ₑ).toReal
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsupr m _ (h2B m))), ofReal_norm]
  exact le_iSup (fun t : D ↦ ‖g m θ t.1.1 - gInf θ t.1.1‖ₑ) ⟨x, hx⟩
private def fundMatC {Θ : Type*} {n k : ℕ} {T L C L' q : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ}
    (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ) (hq : 1 < q)
    (u : ControlLp T k q) : C(Icc (0 : ℝ) T, StateVec n →L[ℝ] StateVec n) :=
  ⟨fun t ↦ fundMat T F x₀ u θ t.1,
    (continuousOn_fundMat hT hL hθ hs hq u).comp_continuous continuous_subtype_val Subtype.prop⟩
private lemma intIcc_coord_le {T q : ℝ} {k : ℕ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (u : ControlLp T k q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ r in Icc a b, ∑ i : Fin k, |u r i| ≤ Real.sqrt k * ((b - a) ^ (1 - 1 / q) * ‖u‖) :=
  ((integral_mono ((integrableOn_control_coord hq u).mono_set (Icc_subset_Icc ha hb))
    (((integrableOn_control_norm hq u).mono_set (Icc_subset_Icc ha hb)).const_mul _)
    fun _ ↦ sum_abs_controlVec_le_sqrt_mul_norm _).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left (setIntegral_control_norm_le_rpow_mul_norm ha hab hb hq u)
      (Real.sqrt_nonneg _))
/-- Finite-dimensional weak-convergence integral lemma for $G \in C^0([0, T], E)$. -/
theorem tendsto_integral_smul_of_weakTendsto_finDim {T q : ℝ} {k : ℕ} (hq : 1 < q)
  [Fact (1 ≤ ENNReal.ofReal q)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
  (hw : WeakTendsto uSeq uInf) (i : Fin k) {G : ℝ → E} (hG : ContinuousOn G (Icc 0 T)) {t : ℝ}
  (ht : t ∈ Icc 0 T) : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t, uSeq m s i • G s) atTop
  (𝓝 (∫ s in (0 : ℝ)..t, uInf s i • G s)) := by
  let e := (Module.finBasis ℝ E).equivFunL
  let φ j : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
    e.toContinuousLinearMap
  have hproj (u : ControlLp T k q) j : φ j (∫ s in (0 : ℝ)..t, u s i • G s) =
      ∫ s in (0 : ℝ)..t, u s i * φ j (G s) := by
    rw [← (φ j).intervalIntegral_comp_comm (iiSmul ht.1 ((intOn_coord (integrableOn_control hq u)
      i).mono_set (Icc_subset_Icc_right ht.2)) (hG.mono (Icc_subset_Icc_right ht.2)))]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [map_smul, smul_eq_mul]
  rw [show (fun m ↦ ∫ s in (0 : ℝ)..t, uSeq m s i • G s) = fun m ↦ e.symm (fun j ↦
      φ j (∫ s in (0 : ℝ)..t, uSeq m s i • G s)) from funext fun m ↦ by simp [φ],
    show (∫ s in (0 : ℝ)..t, uInf s i • G s) = e.symm (fun j ↦
      φ j (∫ s in (0 : ℝ)..t, uInf s i • G s)) from by simp [φ]]
  exact (e.symm.continuous.tendsto _).comp <| tendsto_pi_nhds.mpr fun j ↦
    (hproj uInf j ▸ tendsto_integral_smul_of_weakTendsto hq hw i
      ((φ j).continuous.comp_continuousOn hG) ht).congr fun m ↦ (hproj (uSeq m) j).symm
/-- Uniform convergence of fundamental matrices $M_{u_m}^\theta \to M_{u_\infty}^\theta$
(`lem:conv_fund_mat`). -/
theorem tendstoUniformlyOn_fundMat_of_weakTendsto {Θ : Type*} {n k : ℕ} {T q L C L' : ℝ}
  (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
  {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ} (hL : 0 ≤ L)
  (hC : 0 ≤ C) (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
  {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
  TendstoUniformlyOn (fun m ↦ fundMat T F x₀ (uSeq m) θ) (fundMat T F x₀ uInf θ) atTop
  (Icc 0 T) := by
  obtain ⟨R, hR0, _, hu_norm⟩ := weakTendsto_norm_bound hw
  have hexp_pos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
  let Umax := Real.sqrt k * (T ^ (1 - 1 / q) * R)
  have hu_L1 m : controlCoordL1 T (uSeq m) ≤ Umax := controlCoordL1_le_Umax hT hq (hu_norm m)
  have hU0 : 0 ≤ Umax := (controlCoordL1_nonneg T (uSeq 0)).trans (hu_L1 0)
  let M_bnd := Real.exp (L * Umax); have hMb_nn : 0 ≤ M_bnd := Real.exp_nonneg _
  have hM_le m {t : ℝ} (ht : t ∈ Icc 0 T) : ‖fundMat T F x₀ (uSeq m) θ t‖ ≤ M_bnd :=
    have _ := controlCoordL1_nonneg T (uSeq m); have _ := hu_L1 m
    (norm_fundMat_le hT hL hθ hs hq (uSeq m) ht).trans (Real.exp_le_exp.mpr (by gcongr))
  let K_hold := L * M_bnd * (Real.sqrt k * R); let cmap := fundMatC hT hL x₀ hθ hs hq
  have hhold (s t : Icc (0 : ℝ) T) (m : ℕ) :
      dist (cmap (uSeq m) s) (cmap (uSeq m) t) ≤ K_hold * (dist s t) ^ (1 - 1 / q) := by
    wlog hst : s.1 ≤ t.1 generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
    have hint := (isCaratheodoryLipschitzOn_fundMat hT hL x₀ hθ hs
      (integrableOn_control hq (uSeq m))).integrableOn_comp
      (continuousOn_fundMat (x₀ := x₀) hT hL hθ hs hq (uSeq m))
    have hdiff : cmap (uSeq m) t - cmap (uSeq m) s = ∫ r in s.1..t.1,
        (linMatrix T F x₀ (uSeq m) θ r).comp (fundMat T F x₀ (uSeq m) θ r) := by
      change fundMat T F x₀ (uSeq m) θ t.1 - fundMat T F x₀ (uSeq m) θ s.1 = _
      rw [fundMat_eq_add_intervalIntegral (x₀ := x₀) hT hL hθ hs hq (uSeq m) t.1 t.2,
        fundMat_eq_add_intervalIntegral (x₀ := x₀) hT hL hθ hs hq (uSeq m) s.1 s.2,
        ← intervalIntegral.integral_add_adjacent_intervals (iiIcc hint le_rfl s.2.1
          (hst.trans t.2.2)) (iiIcc hint s.2.1 hst t.2.2)]; abel
    have hi := integrableOn_control_coord hq (uSeq m)
    have hpt : ∀ᵐ r, r ∈ Ioc s.1 t.1 → ‖(linMatrix T F x₀ (uSeq m) θ r).comp
        (fundMat T F x₀ (uSeq m) θ r)‖ ≤ (L * M_bnd) * ∑ i : Fin k, |(uSeq m) r i| :=
      Eventually.of_forall fun r hr ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_linMatrix_le hL x₀ hθ (uSeq m) r) (hM_le m ⟨s.2.1.trans hr.1.le, hr.2.trans t.2.2⟩)
        (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hIcc : (∫ r in Icc s.1 t.1, ∑ i : Fin k, |uSeq m r i|) ≤
        Real.sqrt k * ((t.1 - s.1) ^ (1 - 1 / q) * R) :=
      (intIcc_coord_le hq (uSeq m) s.2.1 hst t.2.2).trans (by gcongr; exact hu_norm m)
    rw [dist_comm, dist_eq_norm, show dist s t = t.1 - s.1 from by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]]
    exact (((hdiff ▸ intervalIntegral.norm_integral_le_of_norm_le hst hpt (iiIcc (hi.const_mul
      (L * M_bnd)) s.2.1 hst t.2.2)).trans_eq (intervalIntegral.integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_of_le hst).trans_le
        ((setIntegral_mono_set (hi.mono_set (Icc_subset_Icc s.2.1 t.2.2)) (Eventually.of_forall
          fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Eventually.of_forall
          Ioc_subset_Icc_self)).trans hIcc)) (by positivity))).trans_eq (by dsimp [K_hold]; ring)
  have hcomp : IsCompact (closure (range fun m ↦ cmap (uSeq m))) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (Metric.equicontinuous_of_continuity_modulus (fun δ ↦ K_hold * δ ^ (1 - 1 / q)) (by
        simpa only [Real.zero_rpow hexp_pos.ne', mul_zero] using
          ((Real.continuous_rpow_const hexp_pos.le).const_mul K_hold).tendsto 0) _ hhold)
      fun t ↦ ⟨closedBall 0 M_bnd, isCompact_closedBall 0 M_bnd, fun m ↦
        mem_closedBall_zero_iff.mpr (hM_le m t.2)⟩
  have htend_cmap : Tendsto (fun m ↦ cmap (uSeq m)) atTop (𝓝 (cmap uInf)) := by
    have _ : FirstCountableTopology (C(Icc (0 : ℝ) T, StateVec n →L[ℝ] StateVec n)) :=
      (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact _
        _).isInducing.firstCountableTopology
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨MLim, _, ms, hms_mono, hms_tend⟩ := hcomp.tendsto_subseq fun j ↦
      subset_closure (mem_range_self (ns j))
    refine ⟨ms, ?_⟩
    let vSeq j := uSeq (ns (ms j))
    let MExt : ℝ → (StateVec n →L[ℝ] StateVec n) := IccExtend hT MLim
    have hw_sub : WeakTendsto vSeq uInf :=
      weakTendsto_iff.mpr ((weakTendsto_iff.mp hw).comp (hns.comp hms_mono.tendsto_atTop))
    have hMExt_cont : ContinuousOn MExt (Icc 0 T) := MLim.continuous.Icc_extend'.continuousOn
    have hMExt_sol t (ht : t ∈ Icc 0 T) : MExt t = ContinuousLinearMap.id ℝ (StateVec n) +
        ∫ s in (0 : ℝ)..t, (linMatrix T F x₀ uInf θ s).comp (MExt s) := by
      have hLHS : Tendsto (fun j ↦ fundMat T F x₀ (vSeq j) θ t) atTop (𝓝 (MExt t)) := by
        simpa only [Function.comp_def, cmap, fundMatC, ContinuousMap.coe_mk, MExt,
          IccExtend_of_mem hT _ ht] using
          (ContinuousMap.tendsto_iff_tendstoUniformly.mp hms_tend).tendsto_at ⟨t, ht⟩
      let compL := ContinuousLinearMap.compL ℝ (StateVec n) (StateVec n) (StateVec n)
      have hGc i (u : ControlLp T k q) M (hM : ContinuousOn M (Icc 0 T)) :
          ContinuousOn (fun s ↦ (fderiv ℝ (fun y ↦ F i y θ)
            (pointwiseTraj T F x₀ u θ s)).comp (M s)) (Icc 0 T) :=
        compL.continuous₂.comp_continuousOn
          (((((goodSmoothParam_iff.mp hs).1 i).continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_pointwiseTraj hT x₀ hθ hq u)).prodMk hM)
      have hsum_eq (u : ControlLp T k q) M (hM : ContinuousOn M (Icc 0 T)) :
          (∫ s in (0 : ℝ)..t, (linMatrix T F x₀ u θ s).comp (M s)) = ∑ i : Fin k, ∫ s in
            (0 : ℝ)..t, u s i • ((fderiv ℝ (fun y ↦ F i y θ)
              (pointwiseTraj T F x₀ u θ s)).comp (M s)) :=
        (intervalIntegral.integral_congr fun s _ ↦ by ext x; simp [linMatrix_apply]).trans
          (iiSumSmul ht.1 (fun i ↦ (intOn_coord (integrableOn_control hq u) i).mono_set
            (Icc_subset_Icc_right ht.2)) fun i ↦ (hGc i u M hM).mono
            (Icc_subset_Icc_right ht.2))
      have hint_sub (i : Fin k) : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t, vSeq j s i •
          ((fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ (vSeq j) θ s)).comp
            (fundMat T F x₀ (vSeq j) θ s))) atTop (𝓝 (∫ s in (0 : ℝ)..t, uInf s i •
          ((fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ uInf θ s)).comp (MExt s)))) := by
        let Gj j s := (fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ (vSeq j) θ s)).comp
          (fundMat T F x₀ (vSeq j) θ s)
        let Ginf s := (fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ uInf θ s)).comp (MExt s)
        have hGinf_c := hGc i uInf MExt hMExt_cont
        have hGj_c j := hGc i (vSeq j) (fundMat T F x₀ (vSeq j) θ)
          (continuousOn_fundMat (x₀ := x₀) hT hL hθ hs hq (vSeq j))
        have hdiff : Tendsto (fun j ↦ ∫ s in (0 : ℝ)..t, vSeq j s i • (Gj j s - Ginf s)) atTop
            (𝓝 0) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          let δ := ε / (2 * (max L' 0 * M_bnd + L + 1) * (Umax + 1))
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp
              (tendstoUniformlyOn_pointwiseTraj_of_weakTendsto hT hq x₀ hL hC hθ hw_sub) δ
              (by positivity), Metric.tendstoUniformly_iff.mp
              (ContinuousMap.tendsto_iff_tendstoUniformly.mp hms_tend) δ (by positivity)]
            with j hxj hmj
          have hvi := intOn_coord (integrableOn_control hq (vSeq j)) i
          have hvi_le : (∫ s in (0 : ℝ)..t, |vSeq j s i|) ≤ Umax :=
            ((intervalIntegral.integral_mono_on ht.1 (iiIcc hvi.norm le_rfl ht.1 ht.2)
              (iiIcc (integrableOn_control_coord hq _) le_rfl ht.1 ht.2) fun s _ ↦
              (Real.norm_eq_abs _).symm ▸ Finset.single_le_sum (f := fun l : Fin k ↦ |vSeq j s l|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
              (ii_coord_le hq _ ht)).trans (hu_L1 (ns (ms j)))
          have hpt : ∀ᵐ s, s ∈ Ioc 0 t → ‖vSeq j s i • (Gj j s - Ginf s)‖ ≤
              |vSeq j s i| * ((max L' 0 * M_bnd + L) * δ) := Eventually.of_forall fun s hsI ↦ by
            have hsT : s ∈ Icc 0 T := ⟨hsI.1.le, hsI.2.trans ht.2⟩
            have h1 : ‖(fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ (vSeq j) θ s) -
                fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ uInf θ s)).comp
                  (fundMat T F x₀ (vSeq j) θ s)‖ ≤ (max L' 0 * δ) * M_bnd :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
                mul_le_mul (((goodSmoothParam_iff.mp hs).2 i _ _).trans
                (mul_le_mul (le_max_left L' 0) (le_of_lt <| by
                  simpa only [dist_eq_norm, norm_sub_rev] using hxj s hsT) (norm_nonneg _)
                  (le_max_right L' 0))) (hM_le (ns (ms j)) hsT) (norm_nonneg _) (by positivity)
            have h2 : ‖(fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ uInf θ s)).comp
                (fundMat T F x₀ (vSeq j) θ s - MExt s)‖ ≤ L * δ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul
                (hθ.norm_fderiv_le hL i _) (by simpa [cmap, fundMatC, MExt,
                  (IccExtend_of_mem hT _ hsT), dist_eq_norm, norm_sub_rev] using
                  (hmj ⟨s, hsT⟩).le) (norm_nonneg _) hL
            rw [norm_smul, Real.norm_eq_abs, show Gj j s - Ginf s = ((fderiv ℝ (fun y ↦ F i y θ)
              (pointwiseTraj T F x₀ (vSeq j) θ s) - fderiv ℝ (fun y ↦ F i y θ)
                (pointwiseTraj T F x₀ uInf θ s)).comp (fundMat T F x₀ (vSeq j) θ s)) +
              (fderiv ℝ (fun y ↦ F i y θ) (pointwiseTraj T F x₀ uInf θ s)).comp
                (fundMat T F x₀ (vSeq j) θ s - MExt s) from by ext x; simp [Gj, Ginf]]
            exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
              ((add_le_add h1 h2).trans_eq (by ring))) (abs_nonneg _)
          have hI := ((intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt (iiIcc
            (hvi.norm.mul_const _) le_rfl ht.1 ht.2)).trans_eq
            (intervalIntegral.integral_mul_const _ _)).trans
            (mul_le_mul_of_nonneg_right hvi_le (by positivity))
          have hδ0 : 0 ≤ δ := by positivity
          have hlt : Umax * ((max L' 0 * M_bnd + L) * δ) ≤ ε / 2 :=
            calc Umax * ((max L' 0 * M_bnd + L) * δ)
              _ ≤ (Umax + 1) * ((max L' 0 * M_bnd + L + 1) * δ) := mul_le_mul (by linarith)
                  (mul_le_mul_of_nonneg_right (by linarith) hδ0) (by positivity) (by positivity)
              _ = ε / 2 := by dsimp [δ]; field_simp
          rw [dist_zero_right]; linarith
        simpa only [zero_add] using
          (hdiff.add (tendsto_integral_smul_of_weakTendsto_finDim hq hw_sub i hGinf_c ht)).congr
            fun j ↦ by
          have hui := (intOn_coord (integrableOn_control hq (vSeq j)) i).mono_set
            (Icc_subset_Icc_right ht.2)
          simp_rw [smul_sub]
          rw [intervalIntegral.integral_sub (iiSmul ht.1 hui ((hGj_c j).mono
            (Icc_subset_Icc_right ht.2))) (iiSmul ht.1 hui (hGinf_c.mono
            (Icc_subset_Icc_right ht.2))), sub_add_cancel]
      have hRHS := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (StateVec n))).add
        (_root_.tendsto_finsetSum Finset.univ fun i _ ↦ hint_sub i)
      rw [hsum_eq uInf MExt hMExt_cont]; refine tendsto_nhds_unique hLHS (hRHS.congr fun j ↦ ?_)
      rw [← hsum_eq (vSeq j) (fundMat T F x₀ (vSeq j) θ)
        (continuousOn_fundMat (x₀ := x₀) hT hL hθ hs hq _)]
      exact (fundMat_eq_add_intervalIntegral (x₀ := x₀) hT hL hθ hs hq (vSeq j) t ht).symm
    have hy_eq : MLim = cmap uInf := ContinuousMap.ext fun t ↦ by
      simpa only [MExt, IccExtend_of_mem hT _ t.2, cmap, fundMatC, ContinuousMap.coe_mk] using
        eqOn_fundMat_of_eq_add_intervalIntegral (x₀ := x₀) hT hL hθ hs hq uInf hMExt_cont
          hMExt_sol t.2
    rwa [hy_eq] at hms_tend
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp htend_cmap) ε hε] with m hm t ht
  exact hm ⟨t, ht⟩
/-- Uniform convergence of inverse fundamental matrices
$(M_{u_m}^\theta)^{-1} \to (M_{u_\infty}^\theta)^{-1}$ (`lem:conv_fund_mat`). -/
theorem tendstoUniformlyOn_fundMatInv_of_weakTendsto {Θ : Type*} {n k : ℕ} {T q L C L' : ℝ}
  (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
  {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ} (hL : 0 ≤ L)
  (hC : 0 ≤ C) (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
  {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
  TendstoUniformlyOn (fun m ↦ fundMatInv T F x₀ (uSeq m) θ) (fundMatInv T F x₀ uInf θ) atTop
  (Icc 0 T) := by
  obtain ⟨R, _, hRinf, hRm⟩ := weakTendsto_norm_bound hw
  let E := Real.exp (L * (Real.sqrt k * (T ^ (1 - 1 / q) * R)))
  have hE : 0 ≤ E := Real.exp_nonneg _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_fundMat_of_weakTendsto hT hq
    x₀ hL hC hθ hs hw) (ε / (E ^ 2 + 1)) (by positivity)] with m hm t ht
  have hid : fundMatInv T F x₀ (uSeq m) θ t - fundMatInv T F x₀ uInf θ t =
      (fundMatInv T F x₀ (uSeq m) θ t).comp ((fundMat T F x₀ uInf θ t -
        fundMat T F x₀ (uSeq m) θ t).comp (fundMatInv T F x₀ uInf θ t)) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      fundMat_comp_fundMatInv (x₀ := x₀) hT hL hθ hs hq uInf ht, ContinuousLinearMap.comp_id,
      ← ContinuousLinearMap.comp_assoc, fundMatInv_comp_fundMat (x₀ := x₀) hT hL hθ hs hq (uSeq m)
      ht, ContinuousLinearMap.id_comp]
  have _ := controlCoordL1_nonneg T (uSeq m); have _ := controlCoordL1_nonneg T uInf
  have hN1 : ‖fundMatInv T F x₀ (uSeq m) θ t‖ ≤ E := (norm_fundMatInv_le hT hL hθ hs hq _ ht).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (controlCoordL1_le_Umax hT hq (hRm m)) hL))
  have hN2 : ‖fundMatInv T F x₀ uInf θ t‖ ≤ E := (norm_fundMatInv_le hT hL hθ hs hq _ ht).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (controlCoordL1_le_Umax hT hq hRinf) hL))
  rw [dist_comm, dist_eq_norm, hid]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hN1
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((le_of_eq (dist_eq_norm _ _).symm
      ).trans (hm t ht).le) hN2 (norm_nonneg _) (by positivity))) (norm_nonneg _) hE)).trans_lt
    (by rw [show E * (ε / (E ^ 2 + 1) * E) = ε * (E ^ 2 / (E ^ 2 + 1)) by ring]
        exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (by linarith)))
theorem tendsto_unif_fundMat_of_weakTendsto {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {n k : ℕ} {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
  {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
  (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n) : ∀ᵐ θ ∂μ, ∀ (uSeq : ℕ → ControlLp T
  k q) (uInf : ControlLp T k q), WeakTendsto uSeq uInf → Tendsto (fun m ↦ sSup ((fun t ↦
  ‖fundMat T F x₀ (uSeq m) θ t - fundMat T F x₀ uInf θ t‖) '' Icc 0 T)) atTop (𝓝 0) := by
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨_, hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  filter_upwards [hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ hθ hs uSeq uInf hw
  exact tendsto_sSup_of_tendstoUniformlyOn hT (tendstoUniformlyOn_fundMat_of_weakTendsto hT hq x₀
    (fieldAssumptionsWith_iff.mp hFLC).1.le (fieldAssumptionsWith_iff.mp hFLC).2.1.le hθ hs hw)
theorem tendsto_unif_fundMatInv_of_weakTendsto {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  {n k : ℕ} {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
  {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
  (hFs : SmoothFieldAssumptions F μ) (x₀ : Θ → StateVec n) : ∀ᵐ θ ∂μ, ∀ (uSeq : ℕ → ControlLp T
  k q) (uInf : ControlLp T k q), WeakTendsto uSeq uInf → Tendsto (fun m ↦ sSup ((fun t ↦
  ‖fundMatInv T F x₀ (uSeq m) θ t - fundMatInv T F x₀ uInf θ t‖) '' Icc 0 T)) atTop (𝓝 0) := by
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨_, hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  filter_upwards [hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ hθ hs uSeq uInf hw
  exact tendsto_sSup_of_tendstoUniformlyOn hT (tendstoUniformlyOn_fundMatInv_of_weakTendsto hT hq x₀
    (fieldAssumptionsWith_iff.mp hFLC).1.le (fieldAssumptionsWith_iff.mp hFLC).2.1.le hθ hs hw)
section StrongConvHelpers
private lemma ii_norm_clm_integral_le {n k : ℕ} {T q : ℝ} (hT : 0 ≤ T) (hq : 1 < q)
    {a b W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (A : StateVec n →L[ℝ] StateVec n) (B : ℝ → StateVec n →L[ℝ] StateVec n) (w : ℝ → StateVec n)
    (v : ControlLp T k q) {t : ℝ} (ht : t ∈ Icc 0 T) (hA : ‖A‖ ≤ a)
    (hB : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ b) (hw : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ W * ∑ i : Fin k, |v s i|) :
    ‖A (∫ s in (0 : ℝ)..t, B s (w s))‖ ≤ a * (b * W * (Real.sqrt k * T ^ (1 - 1 / q) * ‖v‖)) :=
  (A.le_opNorm _).trans (mul_le_mul hA (((intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun s hsI ↦ ((B s).le_opNorm _).trans (mul_le_mul (hB s ⟨hsI.1.le,
      hsI.2.trans ht.2⟩) (hw s ⟨hsI.1.le, hsI.2.trans ht.2⟩) (norm_nonneg _) hb |>.trans_eq
      (by ring))) (iiIcc ((integrableOn_control_coord hq v).const_mul (b * W)) le_rfl ht.1
      ht.2)).trans_eq (intervalIntegral.integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left ((ii_coord_le hq v ht).trans ((controlCoordL1_le_Umax hT hq
      (le_rfl (a := ‖v‖))).trans_eq (mul_assoc _ _ _).symm)) (mul_nonneg hb hW)))
    (norm_nonneg _) ha)
private lemma norm_pointwiseLinTraj_sub_le {Θ : Type*} {n k : ℕ} {T q L C L' Umax : ℝ}
    (hT : 0 ≤ T) (hq : 1 < q)
    {F : Fin k → StateVec n → Θ → StateVec n} (x₀ : Θ → StateVec n) {θ : Θ} (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
    (u₁ u₂ v : ControlLp T k q) (hu₁ : controlCoordL1 T u₁ ≤ Umax)
    (hu₂ : controlCoordL1 T u₂ ≤ Umax) {t : ℝ} (ht : t ∈ Icc 0 T) {dM dN dX : ℝ} (hdM0 : 0 ≤ dM)
    (hdN0 : 0 ≤ dN) (hdX0 : 0 ≤ dX) (hdM : ‖fundMat T F x₀ u₁ θ t - fundMat T F x₀ u₂ θ t‖ ≤ dM)
    (hdN : ∀ s ∈ Icc 0 T, ‖fundMatInv T F x₀ u₁ θ s - fundMatInv T F x₀ u₂ θ s‖ ≤ dN)
    (hdX : ∀ s ∈ Icc 0 T, ‖pointwiseTraj T F x₀ u₁ θ s - pointwiseTraj T F x₀ u₂ θ s‖ ≤ dX) :
    ‖pointwiseLinTraj T F x₀ u₁ v θ t - pointwiseLinTraj T F x₀ u₂ v θ t‖ ≤
      ((Real.exp (L * Umax) * (Real.sqrt k * T ^ (1 - 1 / q))) *
        ((C + L * ((‖x₀ θ‖ + C * Umax) * Real.exp (L * Umax))) * (dM + dN) +
          Real.exp (L * Umax) * L * dX)) * ‖v‖ := by
  set E := Real.exp (L * Umax); have hE : 0 ≤ E := Real.exp_nonneg _
  have hU0 : 0 ≤ Umax := (controlCoordL1_nonneg T u₁).trans hu₁
  set Bx := (‖x₀ θ‖ + C * Umax) * E; set BF := C + L * Bx; have hBF : 0 ≤ BF := by positivity
  have hX (u : ControlLp T k q) (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖pointwiseTraj T F x₀ u θ s‖ ≤ Bx :=
    have _ := (controlCoordL1_nonneg T u).trans hu
    (norm_pointwiseTraj_le hT x₀ hθ hq u hsI).trans (by dsimp only [Bx, E]; gcongr)
  have hM (u : ControlLp T k q) (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖fundMat T F x₀ u θ s‖ ≤ E :=
    (norm_fundMat_le hT hL hθ hs hq u hsI).trans (Real.exp_le_exp.mpr (by gcongr))
  have hN (u : ControlLp T k q) (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖fundMatInv T F x₀ u θ s‖ ≤ E :=
    (norm_fundMatInv_le hT hL hθ hs hq u hsI).trans (Real.exp_le_exp.mpr (by gcongr))
  set M₁ := fundMat T F x₀ u₁ θ; set N₁ := fundMatInv T F x₀ u₁ θ
  set M₂ := fundMat T F x₀ u₂ θ; set N₂ := fundMatInv T F x₀ u₂ θ
  set b₁ := linForcing T F x₀ u₁ v θ; set b₂ := linForcing T F x₀ u₂ v θ
  have hb₁ {s} (hsI : s ∈ Icc 0 T) : ‖b₁ s‖ ≤ BF * ∑ i : Fin k, |v s i| := by
    rw [show b₁ s = ∑ i : Fin k, v s i • F i (pointwiseTraj T F x₀ u₁ θ s) θ from
      linForcing_apply ..]
    exact norm_sum_smul_le Finset.univ (fun i ↦ v s i)
      (fun i ↦ F i (pointwiseTraj T F x₀ u₁ θ s) θ) fun i _ ↦ (hθ.norm_le i _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hX u₁ hu₁ hsI) hL) C)
  have hii {N : ℝ → StateVec n →L[ℝ] StateVec n} (hNc : ContinuousOn N (Icc 0 T))
      (u : ControlLp T k q) :
      IntervalIntegrable (fun s ↦ N s (linForcing T F x₀ u v θ s)) volume 0 t :=
    iiIcc (intOn_clm_apply hNc (integrableOn_linForcing hT x₀ hθ
      (integrableOn_control hq u) (integrableOn_control hq v))) le_rfl ht.1 ht.2
  have hi₁ := hii (continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u₁) u₁
  have hi₂ := hii (continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u₂) u₂
  have hi₁₂ := hii (continuousOn_fundMatInv (x₀ := x₀) hT hL hθ hs hq u₂) u₁
  have hsplit : pointwiseLinTraj T F x₀ u₁ v θ t - pointwiseLinTraj T F x₀ u₂ v θ t =
      (M₁ t - M₂ t) (∫ s in (0 : ℝ)..t, N₁ s (b₁ s)) +
        M₂ t (∫ s in (0 : ℝ)..t, (N₁ s - N₂ s) (b₁ s)) +
        M₂ t (∫ s in (0 : ℝ)..t, N₂ s (b₁ s - b₂ s)) := by
    have hsub1 : (∫ s in (0 : ℝ)..t, (N₁ s - N₂ s) (b₁ s)) =
        (∫ s in (0 : ℝ)..t, N₁ s (b₁ s)) - ∫ s in (0 : ℝ)..t, N₂ s (b₁ s) :=
      (intervalIntegral.integral_congr fun _ _ ↦ sub_apply ..).trans
        (intervalIntegral.integral_sub hi₁ hi₁₂)
    have hsub2 : (∫ s in (0 : ℝ)..t, N₂ s (b₁ s - b₂ s)) =
        (∫ s in (0 : ℝ)..t, N₂ s (b₁ s)) - ∫ s in (0 : ℝ)..t, N₂ s (b₂ s) :=
      (intervalIntegral.integral_congr fun _ _ ↦ map_sub ..).trans
        (intervalIntegral.integral_sub hi₁₂ hi₂)
    rw [pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u₁ v ht,
      pointwiseLinTraj_eq_fundMat_mul_integral hT hL hθ hs hq u₂ v ht,
      hsub1, hsub2, sub_apply, map_sub, map_sub]
    abel
  have ht1 := ii_norm_clm_integral_le hT hq hdM0 hE hBF (M₁ t - M₂ t) N₁ b₁ v ht hdM
    (fun _ hsI ↦ hN u₁ hu₁ hsI) fun _ hsI ↦ hb₁ hsI
  have ht2 := ii_norm_clm_integral_le hT hq hE hdN0 hBF (M₂ t) (fun s ↦ N₁ s - N₂ s) b₁ v ht
    (hM u₂ hu₂ ht) hdN fun _ hsI ↦ hb₁ hsI
  have ht3 := ii_norm_clm_integral_le hT hq hE hE (mul_nonneg hL hdX0) (M₂ t) N₂
    (fun s ↦ b₁ s - b₂ s) v ht (hM u₂ hu₂ ht) (fun _ hsI ↦ hN u₂ hu₂ hsI) fun s hsI ↦ by
      dsimp only [b₁, b₂]; simp only [linForcing_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      exact norm_sum_smul_le Finset.univ (fun i ↦ v s i)
        (fun i ↦ F i (pointwiseTraj T F x₀ u₁ θ s) θ - F i (pointwiseTraj T F x₀ u₂ θ s) θ)
        fun i _ ↦ ((goodFieldParam_iff.mp hθ).1 i _ _).trans
          (mul_le_mul_of_nonneg_left (hdX s hsI) hL)
  have hsum_le : ‖pointwiseLinTraj T F x₀ u₁ v θ t - pointwiseLinTraj T F x₀ u₂ v θ t‖ ≤
      dM * (E * BF * (Real.sqrt k * T ^ (1 - 1 / q) * ‖v‖)) +
      E * (dN * BF * (Real.sqrt k * T ^ (1 - 1 / q) * ‖v‖)) +
      E * (E * (L * dX) * (Real.sqrt k * T ^ (1 - 1 / q) * ‖v‖)) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
  exact hsum_le.trans_eq (by ring)
private lemma tendsto_eLpNorm_err_aux {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {p₁ E Cq L C : ℝ}
    (hE : 0 ≤ E) (hCq : 0 ≤ Cq) (hL : 0 ≤ L) (hC : 0 ≤ C) {Bx : Θ → ℝ}
    (hBx : MemLp Bx (ENNReal.ofReal p₁) μ) (hBx0 : ∀ᵐ θ ∂μ, 0 ≤ Bx θ)
    {dM dN dX : ℕ → Θ → ℝ} (hmM : ∀ m, AEMeasurable (dM m) μ) (hmN : ∀ m, AEMeasurable (dN m) μ)
    (hmX : ∀ m, AEMeasurable (dX m) μ)
    (hdM : ∀ᵐ θ ∂μ, (∀ m, 0 ≤ dM m θ ∧ dM m θ ≤ 2 * E) ∧ Tendsto (fun m ↦ dM m θ) atTop (𝓝 0))
    (hdN : ∀ᵐ θ ∂μ, (∀ m, 0 ≤ dN m θ ∧ dN m θ ≤ 2 * E) ∧ Tendsto (fun m ↦ dN m θ) atTop (𝓝 0))
    (hdX : ∀ᵐ θ ∂μ, (∀ m, 0 ≤ dX m θ ∧ dX m θ ≤ 2 * Bx θ) ∧ Tendsto (fun m ↦ dX m θ) atTop (𝓝 0))
    (err : ℕ → Θ → ℝ)
    (herr : ∀ m θ, err m θ = (E * Cq) * ((C + L * Bx θ) * (dM m θ + dN m θ) + E * L * dX m θ)) :
    (∀ m, MemLp (err m) (ENNReal.ofReal p₁) μ) ∧
      Tendsto (fun m ↦ (eLpNorm (err m) (ENNReal.ofReal p₁) μ).toReal) atTop (𝓝 0) := by
  have hBF : MemLp (fun θ ↦ C + L * Bx θ) (ENNReal.ofReal p₁) μ :=
    (memLp_const C).add (hBx.const_mul L)
  let dom θ := (E * Cq) * ((C + L * Bx θ) * (4 * E) + E * L * (2 * Bx θ))
  have hdom : MemLp dom (ENNReal.ofReal p₁) μ :=
    ((hBF.mul_const (4 * E)).add ((hBx.const_mul 2).const_mul (E * L))).const_mul (E * Cq)
  have hm m : AEStronglyMeasurable (err m) μ :=
    ((((hBF.aestronglyMeasurable.aemeasurable.mul ((hmM m).add (hmN m))).add
      ((hmX m).const_mul (E * L))).const_mul (E * Cq)).aestronglyMeasurable).congr
      (Eventually.of_forall fun θ ↦ (herr m θ).symm)
  have hbnd m : ∀ᵐ θ ∂μ, 0 ≤ err m θ ∧ err m θ ≤ dom θ := by
    filter_upwards [hBx0, hdM, hdN, hdX] with θ _ ⟨hMb, _⟩ ⟨hNb, _⟩ ⟨hXb, _⟩
    have := (hMb m).1; have := (hNb m).1; have := (hXb m).1
    have := (hMb m).2; have := (hNb m).2; have := (hXb m).2
    refine ⟨by rw [herr]; positivity, by rw [herr]; dsimp [dom]; gcongr; linarith⟩
  have hle m : ∀ᵐ θ ∂μ, ‖err m θ - 0‖ₑ ≤ 1 * ‖dom θ‖ₑ := (hbnd m).mono fun θ ⟨h0, h1⟩ ↦ by
    simpa only [sub_zero, one_mul, Real.eNorm_of_nonneg h0, Real.eNorm_of_nonneg (h0.trans h1)]
      using ENNReal.ofReal_le_ofReal h1
  refine ⟨fun m ↦ hdom.mono' (hm m) ((hbnd m).mono fun _ ⟨h0, _⟩ ↦ by
    rwa [Real.norm_of_nonneg h0]), ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (1 : ℝ≥0)) ENNReal.ofReal_ne_top
      (Eventually.of_forall hm) hdom (Eventually.of_forall hle) (by
        filter_upwards [hdM, hdN, hdX] with θ ⟨_, tM⟩ ⟨_, tN⟩ ⟨_, tX⟩
        simpa only [← herr, add_zero, mul_zero] using
          (((tM.add tN).const_mul (C + L * Bx θ)).add (tX.const_mul (E * L))).const_mul
            (E * Cq)))).congr fun _ ↦ congrArg (fun f ↦
      (eLpNorm f (ENNReal.ofReal p₁) μ).toReal) (funext fun _ ↦ sub_zero _)⟩
private lemma opNorm_sub_le_eLpNorm_of_ae {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {n k : ℕ} {T q p₀ p₁ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
    [Fact (1 ≤ ENNReal.ofReal p₁)] {F : Fin k → StateVec n → Θ → StateVec n}
    (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) (u₁ u₂ : ControlLp T k q) {err : Θ → ℝ}
    (herr_mem : MemLp err (ENNReal.ofReal p₁) μ)
    (herr_pt : ∀ (v : ControlLp T k q) (t : Icc (0 : ℝ) T), ∀ᵐ θ ∂μ,
      ‖pointwiseLinTraj T F x₀ u₁ v θ t.1 - pointwiseLinTraj T F x₀ u₂ v θ t.1‖ ≤ err θ * ‖v‖) :
    ‖ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u₁ -
      ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀ u₂‖ ≤
      (eLpNorm err (ENNReal.ofReal p₁) μ).toReal := by
  let Lc := ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v ↦
    (ContinuousMap.norm_le _ (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg v))).mpr fun t ↦ ?_
  rw [sub_apply, ContinuousMap.sub_apply]
  have hpt : ∀ᵐ θ ∂μ, ‖((Lc u₁ v t - Lc u₂ v t : EnsembleLp Θ μ n p₁) : Θ → StateVec n) θ‖ ≤
      ‖v‖ * err θ := by
    filter_upwards [Lp.coeFn_sub (Lc u₁ v t) (Lc u₂ v t),
      coeFn_ensembleLinTrajCLM_ae hT hq hp₁ hp₁₀ hF hFs hx₀ u₁ v t,
      coeFn_ensembleLinTrajCLM_ae hT hq hp₁ hp₁₀ hF hFs hx₀ u₂ v t, herr_pt v t]
      with θ hsub h1 h2 hle
    rw [hsub, Pi.sub_apply, h1, h2, mul_comm]; exact hle
  have hmono : eLpNorm (Lc u₁ v t - Lc u₂ v t : EnsembleLp Θ μ n p₁) (ENNReal.ofReal p₁) μ ≤
      eLpNorm (‖v‖ • err) (ENNReal.ofReal p₁) μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt.mono fun θ hθ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_norm]
      exact hθ.trans (mul_le_mul_of_nonneg_left (le_abs_self (err θ)) (norm_nonneg _)))
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top herr_mem.eLpNorm_ne_top)
    (hmono.trans_eq (by rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (norm_nonneg _)]))).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), mul_comm])
private lemma clm_tendsto_of_opNorm_le {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E →L[ℝ] F}
    {g : E →L[ℝ] F} {b : ℕ → ℝ} (h_op : ∀ m, ‖f m - g‖ ≤ b m)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto f atTop (𝓝 g) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) h_op hb)
end StrongConvHelpers
/-- Weak-to-strong operator-norm convergence $D_u X^{u_m} \to D_u X^{u_\infty}$
(`prop:strong_conv_diff`). -/
theorem tendsto_ensembleLinTrajCLM_of_weakTendsto {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [IsProbabilityMeasure μ] {n k : ℕ} {T q p₀ p₁ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₁ : 1 ≤ p₁)
  (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
  [Fact (1 ≤ ENNReal.ofReal p₁)] {F : Fin k → StateVec n → Θ → StateVec n}
  (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
  (hx₀ : InitialDataAssumption x₀ μ p₀) {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q}
  (hw : WeakTendsto uSeq uInf) : Tendsto (fun m ↦ ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F
  hF hFs hx₀ (uSeq m)) atTop (𝓝 (ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁ hp₁₀ F hF hFs hx₀
  uInf)) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · have hz (u : ControlLp 0 k q) :
        ensembleLinTrajCLM 0 q μ p₀ p₁ le_rfl hq hp₁ hp₁₀ F hF hFs hx₀ u = 0 :=
      ContinuousLinearMap.ext fun v ↦ ContinuousMap.ext fun t ↦ by
        obtain rfl : t = ⟨0, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
        simp [ensembleLinTraj_zero le_rfl]
    simp_rw [hz]; exact tendsto_const_nhds
  obtain ⟨_, hx₀_mem⟩ := initialDataAssumption_iff.mp hx₀
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨L', hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  have hL := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  have hgood := hFLC.ae_goodFieldParam.and hFsL'.ae_goodSmoothParam
  obtain ⟨R, _, hRinf, hRm⟩ := weakTendsto_norm_bound hw
  let Umax := Real.sqrt k * (T ^ (1 - 1 / q) * R); let Cq := Real.sqrt k * T ^ (1 - 1 / q)
  have hUm m : controlCoordL1 T (uSeq m) ≤ Umax := controlCoordL1_le_Umax hTpos.le hq (hRm m)
  have hUinf : controlCoordL1 T uInf ≤ Umax := controlCoordL1_le_Umax hTpos.le hq hRinf
  let E := Real.exp (L * Umax)
  have hE : 0 ≤ E := Real.exp_nonneg _; have hCq : 0 ≤ Cq := by positivity
  let Bx θ := (‖x₀ θ‖ + C * Umax) * E
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have _ : Countable D := hD_cnt.to_subtype
  have hBx_mem : MemLp Bx (ENNReal.ofReal p₁) μ := ((hx₀_mem.norm.add (memLp_const
    (C * Umax))).mul_const E).mono_exponent (ENNReal.ofReal_le_ofReal hp₁₀)
  have hX_le {θ} (hθ : GoodFieldParam F L C θ) (u : ControlLp T k q)
      (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖pointwiseTraj T F x₀ u θ s‖ ≤ Bx θ :=
    have _ := (controlCoordL1_nonneg T u).trans hu
    (norm_pointwiseTraj_le hTpos.le x₀ hθ hq u hsI).trans (by dsimp only [Bx, E]; gcongr)
  have hM_le {θ} (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
      (u : ControlLp T k q) (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖fundMat T F x₀ u θ s‖ ≤ E := (norm_fundMat_le hTpos.le hL hθ hs hq u hsI).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hL))
  have hN_le {θ} (hθ : GoodFieldParam F L C θ) (hs : GoodSmoothParam F L' θ)
      (u : ControlLp T k q) (hu : controlCoordL1 T u ≤ Umax) {s} (hsI : s ∈ Icc 0 T) :
      ‖fundMatInv T F x₀ u θ s‖ ≤ E := (norm_fundMatInv_le hTpos.le hL hθ hs hq u hsI).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hL))
  have hxa := hx₀_mem.aestronglyMeasurable
  obtain ⟨dM, hmM, hdM⟩ := denseSupNorm_sub_props (g := fun m θ r ↦ fundMat T F x₀ (uSeq m) θ r)
    (gInf := fun θ r ↦ fundMat T F x₀ uInf θ r) (B := fun _ ↦ E) hTpos.le hD_dense
    (fun m _ hr ↦ measurable_fundMat_eval (x₀ := x₀) hTpos.le hF hFs hxa hq (uSeq m) hr)
    (fun _ hr ↦ measurable_fundMat_eval (x₀ := x₀) hTpos.le hF hFs hxa hq uInf hr)
    ((hgood.and (tendsto_unif_fundMat_of_weakTendsto hTpos.le hq hF hFs x₀)).mono fun _
      ⟨⟨hθ, hs⟩, hl⟩ ↦ ⟨fun m ↦ continuousOn_fundMat hTpos.le hL hθ hs hq (uSeq m),
        continuousOn_fundMat hTpos.le hL hθ hs hq uInf,
        fun m _ hr ↦ hM_le hθ hs (uSeq m) (hUm m) hr, fun _ hr ↦ hM_le hθ hs uInf hUinf hr,
        hl uSeq uInf hw⟩)
  obtain ⟨dN, hmN, hdN⟩ := denseSupNorm_sub_props
    (g := fun m θ r ↦ fundMatInv T F x₀ (uSeq m) θ r)
    (gInf := fun θ r ↦ fundMatInv T F x₀ uInf θ r) (B := fun _ ↦ E) hTpos.le hD_dense
    (fun m _ hr ↦ measurable_fundMatInv_eval (x₀ := x₀) hTpos.le hF hFs hxa hq (uSeq m) hr)
    (fun _ hr ↦ measurable_fundMatInv_eval (x₀ := x₀) hTpos.le hF hFs hxa hq uInf hr)
    ((hgood.and (tendsto_unif_fundMatInv_of_weakTendsto hTpos.le hq hF hFs x₀)).mono fun _
      ⟨⟨hθ, hs⟩, hl⟩ ↦ ⟨fun m ↦ continuousOn_fundMatInv hTpos.le hL hθ hs hq (uSeq m),
        continuousOn_fundMatInv hTpos.le hL hθ hs hq uInf,
        fun m _ hr ↦ hN_le hθ hs (uSeq m) (hUm m) hr, fun _ hr ↦ hN_le hθ hs uInf hUinf hr,
        hl uSeq uInf hw⟩)
  obtain ⟨dX, hmX, hdX⟩ := denseSupNorm_sub_props
    (g := fun m θ r ↦ pointwiseTraj T F x₀ (uSeq m) θ r)
    (gInf := fun θ r ↦ pointwiseTraj T F x₀ uInf θ r) (B := Bx) hTpos.le hD_dense
    (fun m _ hr ↦ measurable_pointwiseTraj_eval hTpos.le hF hxa hq (uSeq m) hr)
    (fun _ hr ↦ measurable_pointwiseTraj_eval hTpos.le hF hxa hq uInf hr)
    ((hgood.and (tendsto_unif_pointwiseTraj_of_weakTendsto hTpos.le hq hF x₀)).mono fun _
      ⟨⟨hθ, _⟩, hl⟩ ↦ ⟨fun m ↦ continuousOn_pointwiseTraj hTpos.le x₀ hθ hq (uSeq m),
        continuousOn_pointwiseTraj hTpos.le x₀ hθ hq uInf,
        fun m _ hr ↦ hX_le hθ (uSeq m) (hUm m) hr, fun _ hr ↦ hX_le hθ uInf hUinf hr,
        hl uSeq uInf hw⟩)
  let errM m θ := (E * Cq) * ((C + L * Bx θ) * (dM m θ + dN m θ) + E * L * dX m θ)
  obtain ⟨herr_mem, heLp_lim⟩ := tendsto_eLpNorm_err_aux hE hCq hL hC hBx_mem
    (Eventually.of_forall fun _ ↦ by dsimp [Bx]; positivity) hmM hmN hmX
    (hdM.mono fun _ ⟨h1, h2⟩ ↦ ⟨fun m ↦ ⟨(h1 m).1, (h1 m).2.1⟩, h2⟩)
    (hdN.mono fun _ ⟨h1, h2⟩ ↦ ⟨fun m ↦ ⟨(h1 m).1, (h1 m).2.1⟩, h2⟩)
    (hdX.mono fun _ ⟨h1, h2⟩ ↦ ⟨fun m ↦ ⟨(h1 m).1, (h1 m).2.1⟩, h2⟩) errM fun _ _ ↦ rfl
  refine clm_tendsto_of_opNorm_le (fun m ↦ opNorm_sub_le_eLpNorm_of_ae hT hq hp₁ hp₁₀ hF hFs
    hx₀ (uSeq m) uInf (herr_mem m) fun v t ↦ ?_) heLp_lim
  filter_upwards [hgood, hdM, hdN, hdX] with θ ⟨hθ, hs⟩ ⟨hMb, _⟩ ⟨hNb, _⟩ ⟨hXb, _⟩
  exact norm_pointwiseLinTraj_sub_le hTpos.le hq x₀ hL hC hθ hs (uSeq m) uInf v (hUm m) hUinf t.2
    (hMb m).1 (hNb m).1 (hXb m).1 ((hMb m).2.2 t.1 t.2) (fun s hsI ↦ (hNb m).2.2 s hsI)
    fun s hsI ↦ (hXb m).2.2 s hsI
/-- Continuous Fréchet differentiability $u \mapsto X^u \in C^1(L^q, C^0([0, T], L^{p_1}_\mu))$
(`prop:strong_conv_diff`). -/
theorem contDiff_one_ensembleTrajLp1 {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
  [IsProbabilityMeasure μ] {n k : ℕ} {T q p₀ p₁ : ℝ} (hT : 0 ≤ T) (hq : 1 < q) (hp₀ : 2 ≤ p₀)
  (hp₁ : 1 ≤ p₁) (hp₁₂ : p₁ ≤ p₀ / 2) [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)]
  [Fact (1 ≤ ENNReal.ofReal p₁)] {F : Fin k → StateVec n → Θ → StateVec n}
  (hF : FieldAssumptions F μ) (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
  (hx₀ : InitialDataAssumption x₀ μ p₀) : ContDiff ℝ 1 (fun u : ControlLp T k q ↦
  ensembleTrajLp1 T μ hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F x₀ u) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨fun u ↦ ensembleLinTrajCLM T q μ p₀ p₁ hT hq hp₁
    (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) F hF hFs hx₀ u,
    continuous_iff_seqContinuous.mpr fun _ _ hu ↦ tendsto_ensembleLinTrajCLM_of_weakTendsto hT hq
      hp₁ (hp₁₂.trans (by linarith : p₀ / 2 ≤ p₀)) hF hFs hx₀ (Tendsto.weakTendsto hu),
    hasFDerivAt_ensembleTrajLp1 hT hq hp₀ hp₁ hp₁₂ hF hFs hx₀⟩
end WeakToStrongDerivative

end Papers.arxiv_2605_02791
