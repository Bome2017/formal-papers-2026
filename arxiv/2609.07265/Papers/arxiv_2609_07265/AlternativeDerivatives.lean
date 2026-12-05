module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.FluxAndAltDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Explicit First, Second, Third, and Mixed Derivatives of the Alternative Equations

Formalization of the derivative formulas for the equilibrium parametrization $F$, solvability
system, and alternative equations $f_K$ from Section 4.4 (*The alternative equations*) and Section
5.1 (*Higher derivatives of $f$ and $g$*) of Murad Banaji, *"On the computation of fold and cusp
bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under standard Lean
axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `stateJac_solvabilityMap`, `paramDeriv_solvabilityMap`, `fderiv_equilibriumParam_fst`,
  `fderiv_equilibriumParam_snd`: first-order state and rate-parameter Fréchet derivatives of the
  solvability map and equilibrium parametrization $F$.
- `stateJac_altEqBlockMap`, `paramDeriv_altEqBlockMap`, `paramPartial_altEqBlockMap`,
  `dirParamDeriv_altEqBlockMap`, `dirParamStateJac_altEqBlockMap`: block state Jacobian, parameter
  derivative, coordinate partial, two-parameter directional derivative, and mixed parameter-state
  derivative $\mathcal{D}[\partial_{(\alpha,\mu)} f_K] q$ of `altEqBlockMap`.
- `quadForm_altEqBlockMap_general`, `quadForm_altEqBlockMap`, `quadForm_altEqBlockMap_diag`,
  `cubicForm_altEqBlockMap_diag`: second- and third-order Taylor multilinear forms $B^{(f_K)}$ and
  $C^{(f_K)}$ of `altEqBlockMap`.
- `altEqOutEquivL`, `altEqMap_eq_outEquivL`, `stateJac_altEqMap`, `paramDeriv_altEqMap`,
  `paramPartial_altEqMap`, `dirParamDeriv_altEqMap`, `dirParamStateJac_altEqMap`,
  `quadForm_altEqMap`, `cubicForm_altEqMap`: continuous linear equivalence transport between the
  block map `altEqBlockMap` and square Euclidean map `altEqMap`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`):
  - Section 4.4 (lines 645–683): `\label{eqJF}`, `\label{eqJfstar}`.
  - Section 5.1 (lines 802–849, 1098–1104): `\label{eqhatq}`, and
    $\mathcal{D}[\partial_{(\alpha,\mu)} f_K] q$.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Explicit Derivatives of $F$ and $f_K$ -/

section Derivatives

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
  (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
  (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
  (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)

private lemma eventually_add_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {a : E} (ha : a ∈ s) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ s :=
  ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 a
    (by simp)).eventually (hs.mem_nhds ha)

private lemma hasDerivAt_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ v : E}
    (hf : DifferentiableAt ℝ f x₀) :
    HasDerivAt (fun t : ℝ ↦ f (x₀ + t • v)) (fderiv ℝ f x₀ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hfd : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline

private lemma hasDerivAt_log_affine (a b : ℝ) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a + t * b)) (b / a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  simpa [div_eq_mul_inv, mul_comm] using h1.log (by simpa using ha.ne')

private lemma hasDerivAt_vecMatPow_affine {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    {a : Fin d → ℝ} (ha : a ∈ PosOrthant d) (b : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ ↦ vecMatPow (a + t • b) A) (vecMatPow a A * (A *ᵥ (b / a))) 0 := by
  have hpos := eventually_add_smul_mem (isOpen_posOrthant d) ha b
  refine hasDerivAt_pi.mpr fun r ↦ ?_
  have hev : (fun t : ℝ ↦ vecMatPow (a + t • b) A r) =ᶠ[𝓝 0]
      fun t : ℝ ↦ Real.exp (∑ l : Fin d, A r l * Real.log (a l + t * b l)) := by
    filter_upwards [hpos] with t ht
    rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (A r) (mem_posOrthant_iff.mp ht)]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ l : Fin d, A r l * Real.log (a l + t * b l))
      (∑ l : Fin d, A r l * (b l / a l)) 0 :=
    HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_log_affine (a l) (b l) (mem_posOrthant_iff.mp ha l)).const_mul (A r l)
  have hexp := hsum.exp
  have hval : Real.exp (∑ l : Fin d, A r l * Real.log (a l + 0 * b l)) = vecMatPow a A r := by
    rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (A r) (mem_posOrthant_iff.mp ha)]; simp
  rw [hval] at hexp
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.mul_apply, Matrix.mulVec, dotProduct, Pi.div_apply]

private lemma hasDerivAt_mulVec_div_affine {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    {a : Fin d → ℝ} (ha : a ∈ PosOrthant d) (b c : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ ↦ A *ᵥ (c / (a + t • b))) (-(A *ᵥ ((b / a) * (c / a)))) 0 := by
  refine hasDerivAt_pi.mpr fun r ↦ ?_
  have hterm : ∀ l : Fin d, HasDerivAt (fun t : ℝ ↦ A r l * (c l / (a l + t * b l)))
      (A r l * (-(b l / a l) * (c l / a l))) 0 := fun l ↦ by
    have ha_ne : a l ≠ 0 := (mem_posOrthant_iff.mp ha l).ne'
    have hl : HasDerivAt (fun t : ℝ ↦ a l + t * b l) (b l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b l)).const_add (a l)
    have hmul : HasDerivAt (fun t : ℝ ↦ A r l * (c l * (a l + t * b l)⁻¹))
        (A r l * (c l * (-b l / (a l + 0 * b l) ^ 2))) 0 :=
      ((hl.inv (by simpa using ha_ne)).const_mul (c l)).const_mul (A r l)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [div_eq_mul_inv])).congr_deriv ?_
    simp only [zero_mul, add_zero]; field_simp
  have hsum := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [Matrix.mulVec, dotProduct, Pi.div_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul])).congr_deriv ?_
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Pi.mul_apply, Pi.div_apply,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma iteratedDeriv_sub_const_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) (c : E) (x : ℝ) :
    iteratedDeriv (k + 1) (fun t ↦ f t - c) x = iteratedDeriv (k + 1) f x := by
  have hd : _root_.deriv (fun t ↦ f t - c) = _root_.deriv f := funext fun t ↦ deriv_sub_const c
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hd]

/-- State Jacobian of `solvabilityMap`:
$J^{(\mathrm{solv})}(\alpha_0, \kappa_0) q_1 = h(\alpha_0)^W \circ (W (H q_1 / h(\alpha_0)))$. -/
theorem stateJac_solvabilityMap {α₀ : Fin dα → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (q₁ : Fin dα → ℝ) :
    stateJac (solvabilityMap CS W) (α₀, k₀) q₁ =
      vecMatPow (CS.toFun α₀) W * (W *ᵥ (CS.linPart q₁ / CS.toFun α₀)) := by
  rw [stateJac_apply]
  have hW : HasFDerivAt (fun c ↦ vecMatPow c W)
      (fderiv ℝ (fun c ↦ vecMatPow c W) (CS.toFun α₀)) (CS.toFun α₀) :=
    ((contDiffAt_vecMatPow W (CS.toFun_mem_posOrthant hα₀)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun α ↦ solvabilityMap CS W (α, k₀))
      ((fderiv ℝ (fun c ↦ vecMatPow c W) (CS.toFun α₀)).comp CS.linPart) α₀ := by
    simpa only [Function.comp_def, solvabilityMap_def] using
      (hW.comp α₀ (CS.hasFDerivAt_toFun α₀)).sub_const (vecMatPow k₀ W)
  change (fderiv ℝ (fun α ↦ solvabilityMap CS W (α, k₀)) α₀) q₁ = _
  rw [h1.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_vecMatPow W (CS.toFun_mem_posOrthant hα₀)]

/-- Parameter derivative of `solvabilityMap`:
$\partial_\kappa (\mathrm{solv})(\alpha_0, \kappa_0)\, d\kappa =
-\kappa_0^W \circ (W (d\kappa / \kappa_0))$. -/
theorem paramDeriv_solvabilityMap (α₀ : Fin dα → ℝ) {k₀ : Fin m → ℝ}
    (hk₀ : k₀ ∈ PosOrthant m) (dk : Fin m → ℝ) :
    paramDeriv (solvabilityMap CS W) (α₀, k₀) dk =
      -(vecMatPow k₀ W * (W *ᵥ (dk / k₀))) := by
  rw [paramDeriv_apply]
  have h1 : HasFDerivAt (fun k ↦ solvabilityMap CS W (α₀, k))
      (-(fderiv ℝ (fun k ↦ vecMatPow k W) k₀)) k₀ := by
    simpa only [solvabilityMap_def] using
      (((contDiffAt_vecMatPow W hk₀).differentiableAt (by simp)).hasFDerivAt).const_sub
        (vecMatPow (CS.toFun α₀) W)
  change (fderiv ℝ (fun k ↦ solvabilityMap CS W (α₀, k)) k₀) dk = _
  rw [h1.fderiv, neg_apply, fderiv_vecMatPow W hk₀]

/-- State Fréchet derivative of `equilibriumParam`:
$\partial_{(\alpha,\mu)} F(\alpha_0, \mu_0, \kappa_0)(q_1, q_2) =
x_0 \circ (\widehat{G} (H q_1 / h(\alpha_0)) + \widehat{Q} (q_2 / \mu_0))$. -/
theorem fderiv_equilibriumParam_fst {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (q : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q =
      equilibriumParam CS G Q (α₀, μ₀) k₀ *
        (topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
          topSourceKernel Q *ᵥ (q.2 / μ₀)) := by
  have hcomp := hasDerivAt_comp_add_smul (v := q)
    ((contDiffAt_equilibriumParam_fst CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).differentiableAt
      (by simp))
  have h1 : HasDerivAt (fun t : ℝ ↦ vecMatPow (CS.toFun (α₀ + t • q.1) / k₀) (topGenInverse G))
      (vecMatPow (CS.toFun α₀ / k₀) (topGenInverse G) *
        (topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀))) 0 := by
    have hd := hasDerivAt_vecMatPow_affine (topGenInverse G)
      (div_mem_posOrthant (CS.toFun_mem_posOrthant hα₀) hk₀) (CS.linPart q.1 / k₀)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      congr 1; ext j; rw [CS.toFun_add, map_smul]; simp [add_div, mul_div_assoc])).congr_deriv ?_
    congr 2; ext j
    have hkj := posOrthant_ne_zero hk₀ j
    have hcj := posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) j
    simp only [Pi.div_apply]; field_simp
  have hprod : HasDerivAt (fun t : ℝ ↦ equilibriumParam CS G Q ((α₀, μ₀) + t • q) k₀)
      (equilibriumParam CS G Q (α₀, μ₀) k₀ *
        (topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
          topSourceKernel Q *ᵥ (q.2 / μ₀))) 0 := by
    have hmul := h1.mul (hasDerivAt_vecMatPow_affine (topSourceKernel Q) hμ₀ q.2)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      ext i; simp [equilibriumParam_apply])).congr_deriv ?_
    ext i
    simp only [equilibriumParam_apply, Pi.mul_apply, Pi.add_apply, zero_smul, add_zero]; ring
  exact hcomp.unique hprod

/-- Rate Fréchet derivative of `equilibriumParam`:
$\partial_\kappa F(\alpha_0, \mu_0, \kappa_0)\, d\kappa =
-x_0 \circ (\widehat{G} (d\kappa / \kappa_0))$. -/
theorem fderiv_equilibriumParam_snd {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (dk : Fin m → ℝ) :
    fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀ dk =
      -(equilibriumParam CS G Q (α₀, μ₀) k₀ * (topGenInverse G *ᵥ (dk / k₀))) := by
  have hcomp := hasDerivAt_comp_add_smul (v := dk)
    (((contDiffAt_equilibriumParam CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).comp k₀
      ((contDiff_const (n := (⊤ : ℕ∞))).prodMk contDiff_id).contDiffAt).differentiableAt
      (by simp))
  have hpos := eventually_add_smul_mem (isOpen_posOrthant m) hk₀ dk
  have hdiv : HasDerivAt (fun t : ℝ ↦ vecMatPow (CS.toFun α₀ / (k₀ + t • dk)) (topGenInverse G))
      (-(vecMatPow (CS.toFun α₀ / k₀) (topGenInverse G) * (topGenInverse G *ᵥ (dk / k₀)))) 0 := by
    have hev : (fun t : ℝ ↦ vecMatPow (CS.toFun α₀ / (k₀ + t • dk)) (topGenInverse G)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ vecMatPow (CS.toFun α₀) (topGenInverse G) *
          vecMatPow (k₀ + t • dk) (-topGenInverse G) := by
      filter_upwards [hpos] with t ht
      rw [vecMatPow_div_vec (CS.toFun_mem_posOrthant hα₀) ht, vecMatPow_neg ht, div_eq_mul_inv]
    refine (((hasDerivAt_vecMatPow_affine (-topGenInverse G) hk₀ dk).const_mul
      (vecMatPow (CS.toFun α₀) (topGenInverse G))).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [vecMatPow_div_vec (CS.toFun_mem_posOrthant hα₀) hk₀, vecMatPow_neg hk₀,
      Matrix.neg_mulVec, mul_neg, mul_neg]
    ext i; simp [div_eq_mul_inv, mul_assoc]
  have hprod : HasDerivAt (fun t : ℝ ↦ equilibriumParam CS G Q (α₀, μ₀) (k₀ + t • dk))
      (-(equilibriumParam CS G Q (α₀, μ₀) k₀ * (topGenInverse G *ᵥ (dk / k₀)))) 0 := by
    refine ((hdiv.mul_const (vecMatPow μ₀ (topSourceKernel Q))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        ext i; simp [equilibriumParam_apply])).congr_deriv ?_
    ext i; simp only [equilibriumParam_apply, Pi.neg_apply, Pi.mul_apply]; ring
  exact hcomp.unique hprod

/-- Explicit block state Jacobian $\partial_{(\alpha, \mu)} f_K$ of `altEqBlockMap`. -/
theorem stateJac_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (q : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q =
      (vecMatPow (CS.toFun α₀) W * (W *ᵥ (CS.linPart q.1 / CS.toFun α₀)),
        Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          (topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
            topSourceKernel Q *ᵥ (q.2 / μ₀)))) := by
  have hF : DifferentiableAt ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) :=
    (contDiffAt_equilibriumParam_fst CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).differentiableAt
      (by simp)
  let ZL : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) := Z.mulVecLin.toContinuousLinearMap
  have h2 : HasFDerivAt (fun y ↦ Z *ᵥ equilibriumParam CS G Q y k₀ - K)
      (ZL.comp (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀))) (α₀, μ₀) :=
    (ZL.hasFDerivAt.comp (α₀, μ₀) hF.hasFDerivAt).sub_const K
  have hsolv : DifferentiableAt ℝ (fun α ↦ solvabilityMap CS W (α, k₀)) α₀ :=
    ((contDiffAt_solvabilityMap CS W hα₀ hk₀).comp α₀
      ((contDiff_id (n := (⊤ : ℕ∞))).prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have hprod : HasFDerivAt (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀))
      (((fderiv ℝ (fun α ↦ solvabilityMap CS W (α, k₀)) α₀).comp
        (ContinuousLinearMap.fst ℝ (Fin dα → ℝ) (Fin dQ → ℝ))).prod
        (ZL.comp (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀)))) (α₀, μ₀) := by
    simpa only [Function.comp_def, altEqBlockMap_def] using
      (hsolv.hasFDerivAt.comp (α₀, μ₀) hasFDerivAt_fst).prodMk h2
  rw [stateJac_apply]
  change (fderiv ℝ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) (α₀, μ₀)) q = _
  rw [hprod.fderiv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ← stateJac_apply (solvabilityMap CS W) (α₀, k₀) q.1,
    stateJac_solvabilityMap CS W hα₀ q.1]
  refine Prod.ext rfl ?_
  change Z *ᵥ (fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q) = _
  rw [fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ q]

/-- Explicit parameter derivative $\partial_\kappa f_K$ of `altEqBlockMap`. -/
theorem paramDeriv_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (dk : Fin m → ℝ) :
    paramDeriv (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) dk =
      (-(vecMatPow k₀ W * (W *ᵥ (dk / k₀))),
        -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ * (topGenInverse G *ᵥ (dk / k₀))))) := by
  have h1 : DifferentiableAt ℝ (fun k ↦ solvabilityMap CS W (α₀, k)) k₀ :=
    ((contDiffAt_solvabilityMap CS W hα₀ hk₀).comp k₀
      ((contDiff_const (n := (⊤ : ℕ∞))).prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀ :=
    ((contDiffAt_equilibriumParam CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).comp k₀
      ((contDiff_const (n := (⊤ : ℕ∞))).prodMk contDiff_id).contDiffAt).differentiableAt
      (by simp)
  let ZL : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) := Z.mulVecLin.toContinuousLinearMap
  have h2 : HasFDerivAt (fun k ↦ Z *ᵥ equilibriumParam CS G Q (α₀, μ₀) k - K)
      (ZL.comp (fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀)) k₀ :=
    (ZL.hasFDerivAt.comp k₀ hF.hasFDerivAt).sub_const K
  have hprod : HasFDerivAt (fun k ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀), k))
      ((fderiv ℝ (fun k ↦ solvabilityMap CS W (α₀, k)) k₀).prod
        (ZL.comp (fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀))) k₀ := by
    simpa only [altEqBlockMap_def] using h1.hasFDerivAt.prodMk h2
  rw [paramDeriv_apply]
  change (fderiv ℝ (fun k ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀), k)) k₀) dk = _
  rw [hprod.fderiv, ContinuousLinearMap.prod_apply,
    ← paramDeriv_apply (solvabilityMap CS W) (α₀, k₀) dk,
    paramDeriv_solvabilityMap CS W α₀ hk₀ dk]
  refine Prod.ext rfl ?_
  change Z *ᵥ (fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀ dk) = _
  rw [fderiv_equilibriumParam_snd CS G Q hα₀ hμ₀ hk₀ dk, Matrix.mulVec_neg]

/-- Parameter coordinate partial derivative of `altEqBlockMap`. -/
theorem paramPartial_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m) (i : Fin m) :
    paramPartial (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i =
      (-(vecMatPow k₀ W * (W *ᵥ (Pi.single i 1 / k₀))),
        -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          (topGenInverse G *ᵥ (Pi.single i 1 / k₀))))) := by
  rw [paramPartial_def, paramDeriv_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀]

/-- Two-parameter directional derivative of `altEqBlockMap`. -/
theorem dirParamDeriv_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ =
      (-(vecMatPow k₀ W * (W *ᵥ ((K₁ • Pi.single i 1 + K₂ • Pi.single j 1) / k₀))),
        -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          (topGenInverse G *ᵥ ((K₁ • Pi.single i 1 + K₂ • Pi.single j 1) / k₀))))) := by
  rw [dirParamDeriv_eq_paramDeriv, paramDeriv_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀]

/-- Mixed directional parameter-state derivative $\mathcal{D}[\partial_{(\alpha, \mu)} f_K] q$. -/
theorem dirParamStateJac_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (i j : Fin m) (K₁ K₂ : ℝ) (q : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    dirParamStateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) i j K₁ K₂ q =
      (0, -(Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
        ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) + topSourceKernel Q *ᵥ (q.2 / μ₀)) *
          (topGenInverse G *ᵥ ((K₁ • Pi.single i 1 + K₂ • Pi.single j 1) / k₀)))))) := by
  let qStar := topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) + topSourceKernel Q *ᵥ (q.2 / μ₀)
  let c1 := vecMatPow (CS.toFun α₀) W * (W *ᵥ (CS.linPart q.1 / CS.toFun α₀))
  let L2 : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) :=
    (Z * Matrix.diagonal qStar).mulVecLin.toContinuousLinearMap
  have hev : (fun k ↦ stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k) q) =ᶠ[𝓝 k₀]
      fun k ↦ (c1, L2 (equilibriumParam CS G Q (α₀, μ₀) k)) := by
    filter_upwards [(isOpen_posOrthant m).mem_nhds hk₀] with k hk
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk q]
    refine Prod.ext rfl ?_
    change Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k * qStar) =
      (Z * Matrix.diagonal qStar) *ᵥ equilibriumParam CS G Q (α₀, μ₀) k
    rw [← Matrix.mulVec_mulVec]; congr 1; ext l
    rw [Matrix.mulVec_diagonal, Pi.mul_apply, mul_comm]
  have hF : DifferentiableAt ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀ :=
    ((contDiffAt_equilibriumParam CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).comp k₀
      ((contDiff_const (n := (⊤ : ℕ∞))).prodMk contDiff_id).contDiffAt).differentiableAt
      (by simp)
  have hderiv : HasFDerivAt (fun k ↦ (c1, L2 (equilibriumParam CS G Q (α₀, μ₀) k)))
      ((0 : (Fin m → ℝ) →L[ℝ] (Fin dW → ℝ)).prod
        (L2.comp (fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀))) k₀ :=
    (hasFDerivAt_const c1 k₀).prodMk (L2.hasFDerivAt.comp k₀ hF.hasFDerivAt)
  rw [dirParamStateJac_eq_fderiv, hev.fderiv_eq, hderiv.fderiv]
  refine Prod.ext rfl ?_
  change (Z * Matrix.diagonal qStar) *ᵥ
      (fderiv ℝ (fun k ↦ equilibriumParam CS G Q (α₀, μ₀) k) k₀
        (K₁ • Pi.single i 1 + K₂ • Pi.single j 1)) = _
  rw [fderiv_equilibriumParam_snd CS G Q hα₀ hμ₀ hk₀, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec]
  congr 2; ext l; rw [Matrix.mulVec_diagonal, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]; ring

/-- General bilinear second-order Taylor form $B^{(f_K)}(q, h)$ of `altEqBlockMap`. -/
theorem quadForm_altEqBlockMap_general {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (q h : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h =
      (vecMatPow (CS.toFun α₀) W *
          ((W *ᵥ (CS.linPart q.1 / CS.toFun α₀)) * (W *ᵥ (CS.linPart h.1 / CS.toFun α₀)) -
            W *ᵥ ((CS.linPart q.1 / CS.toFun α₀) * (CS.linPart h.1 / CS.toFun α₀))),
        Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) + topSourceKernel Q *ᵥ (q.2 / μ₀)) *
              (topGenInverse G *ᵥ (CS.linPart h.1 / CS.toFun α₀) +
                topSourceKernel Q *ᵥ (h.2 / μ₀)) -
            topGenInverse G *ᵥ
              ((CS.linPart q.1 / CS.toFun α₀) * (CS.linPart h.1 / CS.toFun α₀)) -
            topSourceKernel Q *ᵥ ((q.2 / μ₀) * (h.2 / μ₀))))) := by
  have hcd : ContDiffAt ℝ 2 (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) (α₀, μ₀) :=
    (contDiffAt_altEqBlockMap_fst CS W G Q Z K (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).of_le (by simp)
  rw [quadForm_eq_deriv_deriv hcd q h]
  let c₀ := CS.toFun α₀
  let v := CS.linPart q.1 / c₀; let vh := CS.linPart h.1 / c₀
  let w := q.2 / μ₀; let wh := h.2 / μ₀
  let qStar := topGenInverse G *ᵥ v + topSourceKernel Q *ᵥ w
  let hStar := topGenInverse G *ᵥ vh + topSourceKernel Q *ᵥ wh
  have hinner : (fun t : ℝ ↦ _root_.deriv (fun t' : ℝ ↦
      altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t' • h + t • q, k₀)) 0) =ᶠ[𝓝 0]
      fun t : ℝ ↦
        (vecMatPow (c₀ + t • CS.linPart q.1) W *
            (W *ᵥ (CS.linPart h.1 / (c₀ + t • CS.linPart q.1))),
          Z *ᵥ (equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀ *
            (topGenInverse G *ᵥ (CS.linPart h.1 / (c₀ + t • CS.linPart q.1)) +
              topSourceKernel Q *ᵥ (h.2 / (μ₀ + t • q.2))))) := by
    filter_upwards [eventually_add_smul_mem CS.isOpen_domain hα₀ q.1,
      eventually_add_smul_mem (isOpen_posOrthant dQ) hμ₀ q.2] with t htα htμ
    have hcomp := hasDerivAt_comp_add_smul (v := h)
      ((contDiffAt_altEqBlockMap_fst CS W G Q Z K (y₀ := (α₀ + t • q.1, μ₀ + t • q.2))
        htα htμ hk₀).differentiableAt (by simp))
    have hfun : (fun t' : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t' • h + t • q, k₀)) =
        fun t' : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀ + t • q.1, μ₀ + t • q.2) + t' • h, k₀) := by
      funext t'
      have hpt : (α₀, μ₀) + t' • h + t • q = (α₀ + t • q.1, μ₀ + t • q.2) + t' • h :=
        Prod.ext (by ext i; simp [add_right_comm]) (by ext i; simp [add_right_comm])
      rw [hpt]
    rw [hfun, hcomp.deriv,
      ← stateJac_apply (altEqBlockMap CS W G Q Z K) ((α₀ + t • q.1, μ₀ + t • q.2), k₀) h,
      stateJac_altEqBlockMap CS W G Q Z K htα htμ hk₀ h]
    simp only [CS.toFun_add, map_smul, c₀]
  rw [hinner.deriv_eq]
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W *
        (W *ᵥ (CS.linPart h.1 / (c₀ + t • CS.linPart q.1))))
      (vecMatPow c₀ W * ((W *ᵥ v) * (W *ᵥ vh) - W *ᵥ (v * vh))) 0 := by
    have hmul := (hasDerivAt_vecMatPow_affine W (CS.toFun_mem_posOrthant hα₀)
      (CS.linPart q.1)).mul
      (hasDerivAt_mulVec_div_affine W (CS.toFun_mem_posOrthant hα₀)
        (CS.linPart q.1) (CS.linPart h.1))
    refine hmul.congr_deriv ?_
    ext r; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, zero_smul, add_zero,
      v, vh]; ring
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀)
      (equilibriumParam CS G Q (α₀, μ₀) k₀ * qStar) 0 := by
    have hcomp := hasDerivAt_comp_add_smul (v := q)
      ((contDiffAt_equilibriumParam_fst CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).differentiableAt
        (by simp))
    rw [fderiv_equilibriumParam_fst CS G Q hα₀ hμ₀ hk₀ q] at hcomp
    exact hcomp
  have hL_deriv : HasDerivAt
      (fun t : ℝ ↦ topGenInverse G *ᵥ (CS.linPart h.1 / (c₀ + t • CS.linPart q.1)) +
        topSourceKernel Q *ᵥ (h.2 / (μ₀ + t • q.2)))
      (-(topGenInverse G *ᵥ (v * vh)) - topSourceKernel Q *ᵥ (w * wh)) 0 := by
    have hadd := (hasDerivAt_mulVec_div_affine (topGenInverse G) (CS.toFun_mem_posOrthant hα₀)
      (CS.linPart q.1) (CS.linPart h.1)).add
      (hasDerivAt_mulVec_div_affine (topSourceKernel Q) hμ₀ q.2 h.2)
    refine hadd.congr_deriv ?_; simp [sub_eq_add_neg, v, vh, w, wh, c₀]
  let ZL : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) := Z.mulVecLin.toContinuousLinearMap
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ Z *ᵥ (equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀ *
        (topGenInverse G *ᵥ (CS.linPart h.1 / (c₀ + t • CS.linPart q.1)) +
          topSourceKernel Q *ᵥ (h.2 / (μ₀ + t • q.2)))))
      (Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
        (qStar * hStar - topGenInverse G *ᵥ (v * vh) - topSourceKernel Q *ᵥ (w * wh)))) 0 := by
    refine (ZL.hasFDerivAt.comp_hasDerivAt 0 (hF_deriv.mul hL_deriv)).congr_deriv ?_
    change Z *ᵥ _ = _; congr 1; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, zero_smul, add_zero,
      hStar, vh, wh]; ring
  exact (HasDerivAt.prodMk hd1 hd2).deriv

/-- Bilinear second-order Taylor form $B^{(f_K)}(q, h)$ when $h(\alpha_0)^W = \kappa_0^W$ and
$q \in \ker J^{(f_K)}$. -/
theorem quadForm_altEqBlockMap {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)}
    (hq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q = 0)
    (h : (Fin dα → ℝ) × (Fin dQ → ℝ)) :
    quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q h =
      (-(vecMatPow k₀ W *
          (W *ᵥ ((CS.linPart q.1 / CS.toFun α₀) * (CS.linPart h.1 / CS.toFun α₀)))),
        Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) + topSourceKernel Q *ᵥ (q.2 / μ₀)) *
              (topGenInverse G *ᵥ (CS.linPart h.1 / CS.toFun α₀) +
                topSourceKernel Q *ᵥ (h.2 / μ₀)) -
            topGenInverse G *ᵥ
              ((CS.linPart q.1 / CS.toFun α₀) * (CS.linPart h.1 / CS.toFun α₀)) -
            topSourceKernel Q *ᵥ ((q.2 / μ₀) * (h.2 / μ₀))))) := by
  rw [quadForm_altEqBlockMap_general CS W G Q Z K hα₀ hμ₀ hk₀ q h]
  have hq1 : vecMatPow (CS.toFun α₀) W * (W *ᵥ (CS.linPart q.1 / CS.toFun α₀)) = 0 := by
    have := congrArg Prod.fst hq
    rwa [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ q] at this
  have hWv : W *ᵥ (CS.linPart q.1 / CS.toFun α₀) = 0 := by
    ext r
    exact (mul_eq_zero.mp (congrFun hq1 r)).resolve_left
      (vecMatPow_ne_zero (CS.toFun_mem_posOrthant hα₀) W r)
  rw [hWv, zero_mul, zero_sub, mul_neg, hsolv]

/-- Diagonal second-order Taylor form $B^{(f_K)}(q, q)$ when $h(\alpha_0)^W = \kappa_0^W$ and
$q \in \ker J^{(f_K)}$. -/
theorem quadForm_altEqBlockMap_diag {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)}
    (hq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q = 0) :
    quadForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q =
      (-(vecMatPow k₀ W * (W *ᵥ ((CS.linPart q.1 / CS.toFun α₀) ^ 2))),
        Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
              topSourceKernel Q *ᵥ (q.2 / μ₀)) ^ 2 -
            topGenInverse G *ᵥ ((CS.linPart q.1 / CS.toFun α₀) ^ 2) -
            topSourceKernel Q *ᵥ ((q.2 / μ₀) ^ 2)))) := by
  rw [quadForm_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ hsolv hq q]; simp only [← sq]

private lemma iteratedDeriv_three_exp_sum_log {d : ℕ} (c : Fin d → ℝ)
    {a : Fin d → ℝ} (ha : a ∈ PosOrthant d) (b : Fin d → ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ Real.exp (∑ l : Fin d, c l * Real.log (a l + t * b l))) 0 =
      Real.exp (∑ l : Fin d, c l * Real.log (a l)) *
        ((∑ l : Fin d, c l * (b l / a l)) ^ 3 -
          3 * (∑ l : Fin d, c l * (b l / a l)) * (∑ l : Fin d, c l * (b l / a l) ^ 2) +
          2 * ∑ l : Fin d, c l * (b l / a l) ^ 3) := by
  have hpos := eventually_add_smul_mem (isOpen_posOrthant d) ha b
  let g : ℝ → ℝ := fun t ↦ Real.exp (∑ l : Fin d, c l * Real.log (a l + t * b l))
  let L1 : ℝ → ℝ := fun t ↦ ∑ l : Fin d, c l * (b l / (a l + t * b l))
  let L2 : ℝ → ℝ := fun t ↦ -∑ l : Fin d, c l * (b l / (a l + t * b l)) ^ 2
  let L3 : ℝ → ℝ := fun t ↦ 2 * ∑ l : Fin d, c l * (b l / (a l + t * b l)) ^ 3
  have hline : ∀ t l, HasDerivAt (fun s ↦ a l + s * b l) (b l) t := fun t l ↦ by
    simpa using ((hasDerivAt_id t).mul_const (b l)).const_add (a l)
  have hg1 : ∀ t, a + t • b ∈ PosOrthant d → HasDerivAt g (g t * L1 t) t := fun t ht ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ l : Fin d, c l * Real.log (a l + s * b l)) (L1 t) t :=
      HasDerivAt.fun_sum fun l _ ↦ by
        simpa [div_eq_mul_inv, mul_comm] using
          ((hline t l).log (mem_posOrthant_iff.mp ht l).ne').const_mul (c l)
    exact hsum.exp
  have hL1 : ∀ t, a + t • b ∈ PosOrthant d → HasDerivAt L1 (L2 t) t := fun t ht ↦ by
    have hsum : HasDerivAt L1 (∑ l : Fin d, -(c l * (b l / (a l + t * b l)) ^ 2)) t :=
      HasDerivAt.fun_sum fun l _ ↦ by
        have ha_t : a l + t * b l ≠ 0 := (mem_posOrthant_iff.mp ht l).ne'
        have hd : HasDerivAt (fun s ↦ c l * b l * (a l + s * b l)⁻¹)
            (c l * b l * (-b l / (a l + t * b l) ^ 2)) t :=
          ((hline t l).inv ha_t).const_mul (c l * b l)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          rw [div_eq_mul_inv]; ring)).congr_deriv ?_
        field_simp
    simpa [L2, Finset.sum_neg_distrib] using hsum
  have hL2 : ∀ t, a + t • b ∈ PosOrthant d → HasDerivAt L2 (L3 t) t := fun t ht ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ l : Fin d, c l * (b l / (a l + s * b l)) ^ 2)
        (∑ l : Fin d, -(2 * (c l * (b l / (a l + t * b l)) ^ 3))) t :=
      HasDerivAt.fun_sum fun l _ ↦ by
        have ha_t : a l + t * b l ≠ 0 := (mem_posOrthant_iff.mp ht l).ne'
        have hq : HasDerivAt (fun s ↦ b l * (a l + s * b l)⁻¹)
            (b l * (-b l / (a l + t * b l) ^ 2)) t :=
          ((hline t l).inv ha_t).const_mul (b l)
        have hd : HasDerivAt (fun s ↦ c l * (b l * (a l + s * b l)⁻¹) ^ 2)
            (c l * (2 * (b l * (a l + t * b l)⁻¹) ^ (2 - 1) *
              (b l * (-b l / (a l + t * b l) ^ 2)))) t :=
          (hq.pow 2).const_mul (c l)
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
          rw [div_eq_mul_inv])).congr_deriv ?_
        simp only [Nat.reduceSub, pow_one, inv_eq_one_div]; field_simp
    refine hsum.neg.congr_deriv ?_
    simp only [L3, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hd1 : _root_.deriv g =ᶠ[𝓝 0] fun t ↦ g t * L1 t := by
    filter_upwards [hpos] with t ht; exact (hg1 t ht).deriv
  have hd2 : _root_.deriv (_root_.deriv g) =ᶠ[𝓝 0] fun t ↦ g t * (L1 t ^ 2 + L2 t) := by
    filter_upwards [hd1.deriv, hpos] with t ht_eq ht
    rw [ht_eq]
    have hprod : HasDerivAt (fun s ↦ g s * L1 s) (g t * L1 t * L1 t + g t * L2 t) t :=
      (hg1 t ht).mul (hL1 t ht)
    rw [hprod.deriv]; ring
  have hd3 : _root_.deriv (_root_.deriv (_root_.deriv g)) 0 =
      g 0 * (L1 0 ^ 3 + 3 * L1 0 * L2 0 + L3 0) := by
    rw [hd2.deriv_eq]
    have h0 : a + (0 : ℝ) • b ∈ PosOrthant d := by simpa using ha
    have hprod : HasDerivAt (fun t ↦ g t * (L1 t ^ 2 + L2 t))
        ((g 0 * L1 0) * (L1 0 ^ 2 + L2 0) +
          g 0 * (2 * L1 0 ^ (2 - 1) * L2 0 + L3 0)) 0 :=
      (hg1 0 h0).mul (((hL1 0 h0).pow 2).add (hL2 0 h0))
    rw [hprod.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3]
  simp only [g, L1, L2, L3, zero_mul, add_zero]; ring

/-- Diagonal third-order Taylor form $C^{(f_K)}(q, q, q)$ when $h(\alpha_0)^W = \kappa_0^W$ and
$q \in \ker J^{(f_K)}$. -/
theorem cubicForm_altEqBlockMap_diag {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W)
    {q : (Fin dα → ℝ) × (Fin dQ → ℝ)}
    (hq : stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q = 0) :
    cubicForm (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) q q q =
      ((2 : ℝ) • (vecMatPow k₀ W * (W *ᵥ ((CS.linPart q.1 / CS.toFun α₀) ^ 3))),
        Z *ᵥ (equilibriumParam CS G Q (α₀, μ₀) k₀ *
          ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
              topSourceKernel Q *ᵥ (q.2 / μ₀)) ^ 3 -
            (3 : ℝ) •
              ((topGenInverse G *ᵥ (CS.linPart q.1 / CS.toFun α₀) +
                  topSourceKernel Q *ᵥ (q.2 / μ₀)) *
                (topGenInverse G *ᵥ ((CS.linPart q.1 / CS.toFun α₀) ^ 2) +
                  topSourceKernel Q *ᵥ ((q.2 / μ₀) ^ 2))) +
            (2 : ℝ) • (topGenInverse G *ᵥ ((CS.linPart q.1 / CS.toFun α₀) ^ 3)) +
            (2 : ℝ) • (topSourceKernel Q *ᵥ ((q.2 / μ₀) ^ 3))))) := by
  have hcd : ContDiffAt ℝ 3 (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) (α₀, μ₀) :=
    (contDiffAt_altEqBlockMap_fst CS W G Q Z K (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).of_le (by simp)
  rw [cubicForm_diag_eq_iteratedDeriv_three hcd q]
  let c₀ := CS.toFun α₀
  let v := CS.linPart q.1 / c₀; let w := q.2 / μ₀
  let qStar := topGenInverse G *ᵥ v + topSourceKernel Q *ᵥ w
  have hWv : W *ᵥ v = 0 := by
    have hq1 : vecMatPow c₀ W * (W *ᵥ v) = 0 := by
      have := congrArg Prod.fst hq
      rwa [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ q] at this
    ext r; exact (mul_eq_zero.mp (congrFun hq1 r)).resolve_left
      (vecMatPow_ne_zero (CS.toFun_mem_posOrthant hα₀) W r)
  have hα_nhds := eventually_add_smul_mem CS.isOpen_domain hα₀ q.1
  have hμ_nhds := eventually_add_smul_mem (isOpen_posOrthant dQ) hμ₀ q.2
  have hline_cd : ContDiffAt ℝ 3 (fun t : ℝ ↦ (α₀, μ₀) + t • q) 0 :=
    ((contDiff_const (c := (α₀, μ₀))).add (contDiff_id.smul contDiff_const)).contDiffAt
  have hcd0 : ContDiffAt ℝ 3 (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀))
      ((α₀, μ₀) + (0 : ℝ) • q) := by
    simpa using hcd
  have hslice_cd : ContDiffAt ℝ 3
      (fun t : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t • q, k₀)) 0 :=
    ContDiffAt.comp (g := fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) 0 hcd0 hline_cd
  have hFcd0 : ContDiffAt ℝ 3 (fun y ↦ equilibriumParam CS G Q y k₀)
      ((α₀, μ₀) + (0 : ℝ) • q) := by
    simpa using
      (contDiffAt_equilibriumParam_fst CS G Q (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).of_le (by simp)
  have hFcd : ContDiffAt ℝ 3
      (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀) 0 :=
    ContDiffAt.comp (g := fun y ↦ equilibriumParam CS G Q y k₀) 0 hFcd0 hline_cd
  let π₁ : ((Fin dW → ℝ) × (Fin dZ → ℝ)) →L[ℝ] (Fin dW → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let π₂ : ((Fin dW → ℝ) × (Fin dZ → ℝ)) →L[ℝ] (Fin dZ → ℝ) := ContinuousLinearMap.snd ℝ _ _
  have hfst : (iteratedDeriv 3
      (fun t : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t • q, k₀)) 0).1 =
      iteratedDeriv 3 (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W - vecMatPow k₀ W) 0 := by
    simpa [π₁, Function.comp_def, altEqBlockMap_fst, solvabilityMap_def, CS.toFun_add, map_smul,
      c₀] using (π₁.iteratedDeriv_comp_left hslice_cd (i := 3) le_rfl).symm
  have hsnd : (iteratedDeriv 3
      (fun t : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t • q, k₀)) 0).2 =
      Z *ᵥ iteratedDeriv 3
        (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀) 0 := by
    let ZL : (Fin n → ℝ) →L[ℝ] (Fin dZ → ℝ) := Z.mulVecLin.toContinuousLinearMap
    change π₂ (iteratedDeriv 3
      (fun t : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t • q, k₀)) 0) = _
    rw [← π₂.iteratedDeriv_comp_left hslice_cd (i := 3) le_rfl]
    have hcomp2 : (π₂ ∘ fun t : ℝ ↦ altEqBlockMap CS W G Q Z K ((α₀, μ₀) + t • q, k₀)) =
        fun t : ℝ ↦ Z *ᵥ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀ - K := by
      funext t
      have hpt : (α₀, μ₀) + t • q = (α₀ + t • q.1, μ₀ + t • q.2) := Prod.ext rfl rfl
      simp [π₂, altEqBlockMap_snd, hpt]
    rw [hcomp2, iteratedDeriv_sub_const_eq 2]
    exact ZL.iteratedDeriv_comp_left hFcd (i := 3) le_rfl
  refine Prod.ext (hfst.trans ?_) (hsnd.trans ?_)
  · ext r
    have hWcd0 : ContDiffAt ℝ 3 (fun c ↦ vecMatPow c W) (c₀ + (0 : ℝ) • CS.linPart q.1) := by
      simpa using (contDiffAt_vecMatPow W (CS.toFun_mem_posOrthant hα₀)).of_le (by simp)
    have hWline : ContDiffAt ℝ 3 (fun t : ℝ ↦ c₀ + t • CS.linPart q.1) 0 :=
      ((contDiff_const (c := c₀)).add (contDiff_id.smul contDiff_const)).contDiffAt
    have hWcd : ContDiffAt ℝ 3
        (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W - vecMatPow k₀ W) 0 :=
      (ContDiffAt.comp (g := fun c ↦ vecMatPow c W) 0 hWcd0 hWline).sub contDiffAt_const
    let pr : (Fin dW → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) r
    change pr (iteratedDeriv 3
      (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W - vecMatPow k₀ W) 0) = _
    rw [← pr.iteratedDeriv_comp_left hWcd (i := 3) le_rfl]
    change iteratedDeriv 3
      (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W r - vecMatPow k₀ W r) 0 = _
    rw [iteratedDeriv_sub_const_eq 2]
    have hev : (fun t : ℝ ↦ vecMatPow (c₀ + t • CS.linPart q.1) W r) =ᶠ[𝓝 0]
        fun t : ℝ ↦ Real.exp (∑ l : Fin m, W r l * Real.log (c₀ l + t * CS.linPart q.1 l)) := by
      filter_upwards [hα_nhds] with t ht
      have hpos : c₀ + t • CS.linPart q.1 ∈ PosOrthant m := by
        simpa [CS.toFun_add, map_smul, c₀] using CS.toFun_mem_posOrthant ht
      rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (W r) (mem_posOrthant_iff.mp hpos)]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_three_exp_sum_log (W r) (CS.toFun_mem_posOrthant hα₀)]
    have hexp : Real.exp (∑ l : Fin m, W r l * Real.log (c₀ l)) = vecMatPow k₀ W r := by
      rw [← hsolv, vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (W r)
        (mem_posOrthant_iff.mp (CS.toFun_mem_posOrthant hα₀))]
    rw [hexp, show ∑ l : Fin m, W r l * (CS.linPart q.1 l / c₀ l) = 0 from congrFun hWv r]
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Matrix.mulVec, dotProduct,
      Pi.div_apply, smul_eq_mul]; ring
  · congr 1; ext i
    let pi_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    change pi_i (iteratedDeriv 3
      (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀) 0) = _
    rw [← pi_i.iteratedDeriv_comp_left hFcd (i := 3) le_rfl]
    change iteratedDeriv 3
      (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀ i) 0 = _
    let e := prodFinEquivL m dQ
    let aTot := e (c₀ / k₀, μ₀); let bTot := e (CS.linPart q.1 / k₀, q.2)
    let cRow := e (topGenInverse G i, topSourceKernel Q i)
    have haTot : aTot ∈ PosOrthant (m + dQ) := mem_posOrthant_iff.mpr fun j ↦ by
      refine Fin.addCases (motive := fun j ↦ 0 < aTot j) (fun l ↦ ?_) (fun l ↦ ?_) j
      · simpa [aTot, e] using
          mem_posOrthant_iff.mp (div_mem_posOrthant (CS.toFun_mem_posOrthant hα₀) hk₀) l
      · simpa [aTot, e] using mem_posOrthant_iff.mp hμ₀ l
    have hev : (fun t : ℝ ↦ equilibriumParam CS G Q (α₀ + t • q.1, μ₀ + t • q.2) k₀ i) =ᶠ[𝓝 0]
        fun t : ℝ ↦ Real.exp (∑ j : Fin (m + dQ), cRow j * Real.log (aTot j + t * bTot j)) := by
      filter_upwards [hα_nhds, hμ_nhds] with t htα htμ
      rw [equilibriumParam_apply, vecMatPow_apply, vecMatPow_apply,
        powerLawMonomial_eq_exp_sum_log _
          (mem_posOrthant_iff.mp (div_mem_posOrthant (CS.toFun_mem_posOrthant htα) hk₀)),
        powerLawMonomial_eq_exp_sum_log _ (mem_posOrthant_iff.mp htμ),
        ← Real.exp_add, Fin.sum_univ_add]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [cRow, aTot, bTot, e, prodFinEquivL_apply_castAdd, CS.toFun_add, map_smul,
          Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀]
        rw [add_div, mul_div_assoc]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [cRow, aTot, bTot, e, prodFinEquivL_apply_natAdd, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_three_exp_sum_log cRow haTot bTot]
    have hba_l (l : Fin m) : bTot (Fin.castAdd dQ l) / aTot (Fin.castAdd dQ l) = v l := by
      simp only [bTot, aTot, e, prodFinEquivL_apply_castAdd, Pi.div_apply, v]
      have hkl := posOrthant_ne_zero hk₀ l
      have hcl := posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) l; field_simp
    have hba_r (l : Fin dQ) : bTot (Fin.natAdd m l) / aTot (Fin.natAdd m l) = w l := by
      simp only [bTot, aTot, e, prodFinEquivL_apply_natAdd, Pi.div_apply, w]
    have hexp : Real.exp (∑ j : Fin (m + dQ), cRow j * Real.log (aTot j)) =
        equilibriumParam CS G Q (α₀, μ₀) k₀ i := by
      rw [Fin.sum_univ_add, Real.exp_add, equilibriumParam_apply, vecMatPow_apply, vecMatPow_apply,
        powerLawMonomial_eq_exp_sum_log _
          (mem_posOrthant_iff.mp (div_mem_posOrthant (CS.toFun_mem_posOrthant hα₀) hk₀)),
        powerLawMonomial_eq_exp_sum_log _ (mem_posOrthant_iff.mp hμ₀)]
      congr 2 <;> refine Finset.sum_congr rfl fun l _ ↦ by simp [cRow, aTot, e, c₀]
    have hs1 : ∑ j : Fin (m + dQ), cRow j * (bTot j / aTot j) = qStar i := by
      rw [Fin.sum_univ_add]; simp only [cRow, e, prodFinEquivL_apply_castAdd,
        prodFinEquivL_apply_natAdd, hba_l, hba_r]; rfl
    have hs2 : ∑ j : Fin (m + dQ), cRow j * (bTot j / aTot j) ^ 2 =
        (topGenInverse G *ᵥ (v ^ 2) + topSourceKernel Q *ᵥ (w ^ 2)) i := by
      rw [Fin.sum_univ_add]; simp only [cRow, e, prodFinEquivL_apply_castAdd,
        prodFinEquivL_apply_natAdd, hba_l, hba_r]; rfl
    have hs3 : ∑ j : Fin (m + dQ), cRow j * (bTot j / aTot j) ^ 3 =
        (topGenInverse G *ᵥ (v ^ 3) + topSourceKernel Q *ᵥ (w ^ 3)) i := by
      rw [Fin.sum_univ_add]; simp only [cRow, e, prodFinEquivL_apply_castAdd,
        prodFinEquivL_apply_natAdd, hba_l, hba_r]; rfl
    rw [hexp, hs1, hs2, hs3]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul,
      qStar, v, w, c₀]
    ring

end Derivatives

/-! ## Continuous Linear Equivalence Transport for `altEqMap` -/

section AltEqMapTransport

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
  (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
  (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
  (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)

/-- Output continuous linear equivalence `((Fin dW → ℝ) × (Fin dZ → ℝ)) ≃L[ℝ] (Fin (dα + dQ) → ℝ)`
for `altEqMap` when `hdim : dW + dZ = dα + dQ`. -/
def altEqOutEquivL (hdim : dW + dZ = dα + dQ) :
    ((Fin dW → ℝ) × (Fin dZ → ℝ)) ≃L[ℝ] (Fin (dα + dQ) → ℝ) :=
  (prodFinEquivL dW dZ).trans (castFinEquivL hdim)

/-- Definitional unfolding of `altEqOutEquivL`. -/
theorem altEqOutEquivL_def (hdim : dW + dZ = dα + dQ) :
    altEqOutEquivL hdim = (prodFinEquivL dW dZ).trans (castFinEquivL hdim) := by rfl

/-- Evaluation of `altEqOutEquivL`. -/
@[simp] theorem altEqOutEquivL_apply (hdim : dW + dZ = dα + dQ)
    (uv : (Fin dW → ℝ) × (Fin dZ → ℝ)) :
    altEqOutEquivL hdim uv = castFinEquivL hdim (prodFinEquivL dW dZ uv) := by rfl

/-- Expression of `altEqMap` via `altEqOutEquivL` and `(prodFinEquivL dα dQ).symm`. -/
theorem altEqMap_eq_outEquivL (hdim : dW + dZ = dα + dQ)
    (p : (Fin (dα + dQ) → ℝ) × (Fin m → ℝ)) :
    altEqMap CS W G Q Z K hdim p =
      altEqOutEquivL hdim (altEqBlockMap CS W G Q Z K ((prodFinEquivL dα dQ).symm p.1, p.2)) := by
  rw [altEqMap_def, altEqOutEquivL_apply]

/-- State Jacobian transport between `altEqMap` and `altEqBlockMap`. -/
theorem stateJac_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) :
    stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) =
      (altEqOutEquivL hdim).toContinuousLinearMap.comp
        ((stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)).comp
          (prodFinEquivL dα dQ).symm.toContinuousLinearMap) := by
  have hf : (fun z ↦ altEqMap CS W G Q Z K hdim (z, k₀)) =
      altEqOutEquivL hdim ∘ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) ∘
        (prodFinEquivL dα dQ).symm := by
    funext z; exact altEqMap_eq_outEquivL CS W G Q Z K hdim (z, k₀)
  rw [stateJac_def, hf, (altEqOutEquivL hdim).comp_fderiv,
    (prodFinEquivL dα dQ).symm.comp_right_fderiv, stateJac_def]

/-- Parameter derivative transport between `altEqMap` and `altEqBlockMap`. -/
theorem paramDeriv_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) :
    paramDeriv (altEqMap CS W G Q Z K hdim) (z₀, k₀) =
      (altEqOutEquivL hdim).toContinuousLinearMap.comp
        (paramDeriv (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)) := by
  have hf : (fun k ↦ altEqMap CS W G Q Z K hdim (z₀, k)) =
      altEqOutEquivL hdim ∘ fun k ↦ altEqBlockMap CS W G Q Z K
        ((prodFinEquivL dα dQ).symm z₀, k) := by
    funext k; exact altEqMap_eq_outEquivL CS W G Q Z K hdim (z₀, k)
  rw [paramDeriv_def, hf, (altEqOutEquivL hdim).comp_fderiv, paramDeriv_def]

/-- Parameter coordinate partial transport between `altEqMap` and `altEqBlockMap`. -/
theorem paramPartial_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) (i : Fin m) :
    paramPartial (altEqMap CS W G Q Z K hdim) (z₀, k₀) i =
      altEqOutEquivL hdim
        (paramPartial (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) i) := by
  rw [paramPartial_def, paramDeriv_altEqMap, ContinuousLinearMap.comp_apply, ← paramPartial_def]
  rfl

/-- Two-parameter directional derivative transport between `altEqMap` and `altEqBlockMap`. -/
theorem dirParamDeriv_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j K₁ K₂ =
      altEqOutEquivL hdim
        (dirParamDeriv (altEqBlockMap CS W G Q Z K)
          ((prodFinEquivL dα dQ).symm z₀, k₀) i j K₁ K₂) := by
  rw [dirParamDeriv_eq_paramDeriv, paramDeriv_altEqMap, ContinuousLinearMap.comp_apply,
    ← dirParamDeriv_eq_paramDeriv]
  rfl

/-- Mixed directional parameter-state derivative transport between `altEqMap` and
`altEqBlockMap`. -/
theorem dirParamStateJac_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) (i j : Fin m) (K₁ K₂ : ℝ)
    (q : Fin (dα + dQ) → ℝ) :
    dirParamStateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j K₁ K₂ q =
      altEqOutEquivL hdim
        (dirParamStateJac (altEqBlockMap CS W G Q Z K)
          ((prodFinEquivL dα dQ).symm z₀, k₀) i j K₁ K₂ ((prodFinEquivL dα dQ).symm q)) := by
  have hf : (fun k ↦ stateJac (altEqMap CS W G Q Z K hdim) (z₀, k) q) =
      altEqOutEquivL hdim ∘ fun k ↦ stateJac (altEqBlockMap CS W G Q Z K)
        ((prodFinEquivL dα dQ).symm z₀, k) ((prodFinEquivL dα dQ).symm q) := by
    funext k; rw [stateJac_altEqMap]; rfl
  rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, hf, (altEqOutEquivL hdim).comp_fderiv]
  rfl

/-- Second-order Taylor form transport between `altEqMap` and `altEqBlockMap`. -/
theorem quadForm_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) (u v : Fin (dα + dQ) → ℝ) :
    quadForm (altEqMap CS W G Q Z K hdim) (z₀, k₀) u v =
      altEqOutEquivL hdim
        (quadForm (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
          ((prodFinEquivL dα dQ).symm u) ((prodFinEquivL dα dQ).symm v)) := by
  have hf : (fun z ↦ altEqMap CS W G Q Z K hdim (z, k₀)) =
      altEqOutEquivL hdim ∘ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) ∘
        (prodFinEquivL dα dQ).symm := by
    funext z; exact altEqMap_eq_outEquivL CS W G Q Z K hdim (z, k₀)
  rw [quadForm_def, hf, (altEqOutEquivL hdim).iteratedFDeriv_comp_left,
    (prodFinEquivL dα dQ).symm.iteratedFDeriv_comp_right,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hvec : (fun i : Fin 2 ↦ ((prodFinEquivL dα dQ).symm : _ →L[ℝ] _) (![u, v] i)) =
      ![(prodFinEquivL dα dQ).symm u, (prodFinEquivL dα dQ).symm v] := by
    ext i <;> fin_cases i <;> rfl
  rw [hvec, quadForm_def]
  rfl

/-- Third-order Taylor form transport between `altEqMap` and `altEqBlockMap`. -/
theorem cubicForm_altEqMap (hdim : dW + dZ = dα + dQ)
    (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ) (u v w : Fin (dα + dQ) → ℝ) :
    cubicForm (altEqMap CS W G Q Z K hdim) (z₀, k₀) u v w =
      altEqOutEquivL hdim
        (cubicForm (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
          ((prodFinEquivL dα dQ).symm u) ((prodFinEquivL dα dQ).symm v)
          ((prodFinEquivL dα dQ).symm w)) := by
  have hf : (fun z ↦ altEqMap CS W G Q Z K hdim (z, k₀)) =
      altEqOutEquivL hdim ∘ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) ∘
        (prodFinEquivL dα dQ).symm := by
    funext z; exact altEqMap_eq_outEquivL CS W G Q Z K hdim (z, k₀)
  rw [cubicForm_def, hf, (altEqOutEquivL hdim).iteratedFDeriv_comp_left,
    (prodFinEquivL dα dQ).symm.iteratedFDeriv_comp_right,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hvec : (fun i : Fin 3 ↦ ((prodFinEquivL dα dQ).symm : _ →L[ℝ] _) (![u, v, w] i)) =
      ![(prodFinEquivL dα dQ).symm u, (prodFinEquivL dα dQ).symm v,
        (prodFinEquivL dα dQ).symm w] := by
    ext i <;> fin_cases i <;> rfl
  rw [hvec, cubicForm_def]
  rfl

end AltEqMapTransport

end Papers.arxiv_2609_07265
