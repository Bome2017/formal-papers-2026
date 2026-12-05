module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_21580.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Closed-Form Readiness Gradients, Leverage Trace Identity, and Rotor Dropout

Analytical partial and Fréchet derivatives of the motor-only readiness co-metric $D(v,\alpha)$,
scalar readiness level $L(v,\alpha) = \ln\det D(v,\alpha)$, and safety barrier
$h(v,\alpha) = L(v,\alpha) - \ell_{\min}$, together with the capacity-weighted leverage trace
identity $\sum_i \sigma_i = m$, the rank-one rotor-dropout determinant formula, and uniform or
optimal-spin gradient specializations for the articulated multirotor framework of Silano and Saska
(`arXiv:2609.21580v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasDerivAt_coMetric_v`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasDerivAt_coMetric_alpha`: closed-form
  coordinate partial derivatives of $D(v,\alpha)$ with respect to $v_i$ and $\alpha_i$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVReadiness`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradAlphaReadiness`: closed-form spin and tilt
  gradient vectors $\nabla_v L(v,\alpha)$ and $\nabla_\alpha L(v,\alpha)$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasDerivAt_readinessLevel_v`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.deriv_readinessLevel_v`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasDerivAt_readinessLevel_alpha`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.deriv_readinessLevel_alpha`: coordinate partial
  derivatives $\partial L/\partial v_i = 4\psi_i'(v_i)s_i$ and
  $\partial L/\partial \alpha_i = 8\psi_i(v_i)c_i$ via Jacobi's determinant formula.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVReadinessCLM`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradAlphaReadinessCLM`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessFDerivCLM`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasFDerivAt_readinessLevel_v`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasFDerivAt_readinessLevel`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.hasFDerivAt_barrier`: Fréchet derivatives of
  $L$ and $h$ on spin space and joint actuator state space $(v,\alpha)$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.sum_leverageScore_eq_dim`: leverage-score trace
  identity $\sum_i \sigma_i = m$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetricDropout`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetricDropout_eq_sub`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.det_coMetricDropout`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.leverageScore_le_one`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.leverageScore_lt_one_iff_posDef_coMetricDropout`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevel_sub_dropout_eq_dropoutGap`:
  rank-one rotor-dropout determinant identity, leverage bounds, and exact readiness drop
  $\Delta_i = -\ln(1-\sigma_i)$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.leverageScore_eq_div_of_uniform`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.dropoutGap_eq_log_of_uniform`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVReadiness_vStarVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVReadiness_eq_smul_ones_of_uniform`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.gradVReadiness_eq_smul_ones_of_uniform_score`:
  uniform-leverage dropout gap $\ln(n/(n-m))$, vanishing spin gradient at $v^\star$, and
  collinearity of $\nabla_v L$ with the all-ones vector at uniform symmetric operating points.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{sec:grads}`, `\label{eq:grads}`:
  closed-form spin and tilt partial derivatives of $D(v,\alpha)$ and $L(v,\alpha)$ via Jacobi's
  formula and symmetry of $D(v,\alpha)^{-1}$, together with joint Fréchet differentiability of
  $L$ and $h$.
- `\label{eq:trace}`: leverage-score conservation $\sum_i \sigma_i = \mathrm{tr}(D^{-1}D) = m$.
- `\label{eq:dropout}`: rotor-dropout rank-one determinant identity
  $\det(D - 4\psi_i A_{\bullet i}A_{\bullet i}^\top) = \det(D)(1-\sigma_i)$, readiness drop
  $\Delta_i = -\ln(1-\sigma_i)$, symmetric specialization $\sigma_i = m/n$ and
  $\Delta_i = \ln(n/(n-m))$, vanishing of $\nabla_v L$ at $v^\star$, and proportionality
  $\nabla_v L \propto \mathbf{1}$ under uniform symmetric operating points.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix Matrix.Norms.Operator

namespace ArticulatedMultirotor

variable {m n : ℕ}

section Helpers

private lemma matrix_eq_sum_single (A : Matrix (Fin m) (Fin m) ℝ) :
    A = ∑ j : Fin m, ∑ l : Fin m, A j l • Matrix.single j l (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_boole]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro l _ hlb
      simp [hlb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro j _ hja
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hja]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private lemma hasDerivAt_matrix_of_entry {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {A' : Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (h : ∀ j l : Fin m, HasDerivAt (fun t ↦ A t j l) (A' j l) t₀) :
    HasDerivAt A A' t₀ := by
  have hsum :
      HasDerivAt
        (fun t ↦ ∑ j : Fin m, ∑ l : Fin m, A t j l • Matrix.single j l (1 : ℝ))
        (∑ j : Fin m, ∑ l : Fin m, A' j l • Matrix.single j l (1 : ℝ)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun l _ ↦
      (h j l).smul_const (Matrix.single j l (1 : ℝ))
  rw [← matrix_eq_sum_single A'] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  exact matrix_eq_sum_single (A t)

private abbrev coordCLM (k : ℕ) (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) i

private lemma hasFDerivAt_matrix_of_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin m) (Fin m) ℝ}
    {L : Fin m → Fin m → (E →L[ℝ] ℝ)} {x₀ : E}
    (h : ∀ j l : Fin m, HasFDerivAt (fun x ↦ A x j l) (L j l) x₀) :
    HasFDerivAt A
      (∑ j : Fin m, ∑ l : Fin m, (L j l).smulRight (Matrix.single j l (1 : ℝ))) x₀ := by
  have hsum :=
    HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun j _ ↦
      HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun l _ ↦
        (h j l).smul_const (Matrix.single j l (1 : ℝ))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Finset.sum_apply]
  exact matrix_eq_sum_single (A x)

private lemma sum_smulRight_single_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin m → Fin m → (E →L[ℝ] ℝ)) (dx : E) (j l : Fin m) :
    ((∑ a : Fin m, ∑ b : Fin m, (L a b).smulRight (Matrix.single a b (1 : ℝ))) dx) j l =
      L j l dx := by
  have heq :
      (∑ a : Fin m, ∑ b : Fin m, (L a b).smulRight (Matrix.single a b (1 : ℝ))) dx =
        Matrix.of fun a b ↦ L a b dx := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    exact (matrix_eq_sum_single (Matrix.of fun a b ↦ L a b dx)).symm
  rw [heq, Matrix.of_apply]

private lemma trace_mul_vecMulVec (B : Matrix (Fin m) (Fin m) ℝ) (u w : Fin m → ℝ) :
    (B * Matrix.vecMulVec u w).trace = w ⬝ᵥ (B *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma dotProduct_inv_coMetric_comm (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (u w : Fin m → ℝ) :
    w ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ u) = u ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ w) := by
  have hsymm : ((V.coMetric v α)⁻¹)ᵀ = (V.coMetric v α)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (V.coMetric_isHermitian v α).inv.eq
  calc
    w ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ u)
        = (Matrix.vecMul w (V.coMetric v α)⁻¹) ⬝ᵥ u :=
      Matrix.dotProduct_mulVec w (V.coMetric v α)⁻¹ u
    _ = (((V.coMetric v α)⁻¹)ᵀ *ᵥ w) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
    _ = ((V.coMetric v α)⁻¹ *ᵥ w) ⬝ᵥ u := by rw [hsymm]
    _ = u ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ w) := dotProduct_comm _ _

private lemma hasFDerivAt_log_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin m) (Fin m) ℝ} {F' : E →L[ℝ] Matrix (Fin m) (Fin m) ℝ}
    {g : E →L[ℝ] ℝ} {x₀ : E}
    (hF : HasFDerivAt F F' x₀) (hpos : 0 < (F x₀).det)
    (hg : ∀ dx, g dx = ((F x₀)⁻¹ * F' dx).trace) :
    HasFDerivAt (fun x ↦ Real.log (F x).det) g x₀ := by
  have hunit : IsUnit (F x₀).det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hdet : HasFDerivAt (fun x ↦ (F x).det) ((fderiv ℝ Matrix.det (F x₀)).comp F') x₀ :=
    (Matrix.differentiable_det (F x₀)).hasFDerivAt.comp x₀ hF
  have hlog : HasDerivAt Real.log ((F x₀).det)⁻¹ (F x₀).det :=
    Real.hasDerivAt_log hpos.ne'
  refine (hlog.comp_hasFDerivAt x₀ hdet).congr_fderiv ?_
  ext dx
  rw [hg dx, smul_apply, ContinuousLinearMap.comp_apply,
    Matrix.fderiv_det_apply hunit (F' dx), smul_eq_mul]
  have hne : (F x₀).det ≠ 0 := hpos.ne'
  field_simp

private lemma hasDerivAt_log_det {F : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {F' : Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (hF : HasDerivAt F F' t₀) (hpos : 0 < (F t₀).det) :
    HasDerivAt (fun t ↦ Real.log (F t).det) (((F t₀)⁻¹ * F').trace) t₀ := by
  have hunit : IsUnit (F t₀).det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hdet : HasDerivAt (fun t ↦ (F t).det) (fderiv ℝ Matrix.det (F t₀) F') t₀ :=
    (Matrix.differentiable_det (F t₀)).hasFDerivAt.comp_hasDerivAt t₀ hF
  rw [Matrix.fderiv_det_apply hunit F'] at hdet
  have hlog : HasDerivAt (fun t ↦ Real.log (F t).det)
      (((F t₀).det * ((F t₀)⁻¹ * F').trace) / (F t₀).det) t₀ :=
    hdet.log hpos.ne'
  rwa [mul_div_cancel_left₀ _ hpos.ne'] at hlog

end Helpers

section CoMetricPartials

/-- Coordinate partial derivative of the motor-only readiness co-metric $D(v,\alpha)$ with respect
to rotor spin rate $v_i$:
$\partial D / \partial v_i = 4\psi_i'(v_i) A_{\bullet i} A_{\bullet i}^\top$. -/
theorem hasDerivAt_coMetric_v (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ V.coMetric (Function.update v i t) α)
      ((4 * V.psiDeriv i (v i)) •
        Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i)) (v i) := by
  let M : Fin n → Matrix (Fin m) (Fin m) ℝ :=
    fun k ↦ Matrix.vecMulVec (fun j ↦ V.wrenchMat α j k) (fun j ↦ V.wrenchMat α j k)
  let C : Matrix (Fin m) (Fin m) ℝ :=
    ∑ k ∈ Finset.univ.erase i, (4 * V.psi k (v k)) • M k
  have hmain :
      HasDerivAt (fun t ↦ (4 * V.psi i t) • M i + C)
        ((4 * V.psiDeriv i (v i)) • M i) (v i) :=
    (((V.hasDerivAt_psi i (v i)).const_mul 4).smul_const (M i)).add_const C
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [M, C]
  rw [coMetric_eq_sum_vecMulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Closed-form `deriv` identity for $t \mapsto D(\mathrm{update}(v,i,t), \alpha)$ at $v_i$. -/
theorem deriv_coMetric_v (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    deriv (fun t ↦ V.coMetric (Function.update v i t) α) (v i) =
      (4 * V.psiDeriv i (v i)) •
        Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i) :=
  (V.hasDerivAt_coMetric_v v α i).deriv

/-- Coordinate partial derivative of $D(v,\alpha)$ with respect to tilt angle $\alpha_i$, given an
explicit derivative vector $c'$ for the $i$-th wrench-map column. -/
theorem hasDerivAt_coMetric_alpha_of_hasDerivAt {V : ArticulatedMultirotor m n}
    (v : Fin n → ℝ) {α : Fin n → ℝ} {i : Fin n} {c' : Fin m → ℝ}
    (hcol : HasDerivAt (V.col i) c' (α i)) :
    HasDerivAt (fun s ↦ V.coMetric v (Function.update α i s))
      ((4 * V.psi i (v i)) •
        (Matrix.vecMulVec c' (fun j ↦ V.wrenchMat α j i) +
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) c')) (α i) := by
  have hcoord : ∀ j : Fin m, HasDerivAt (fun s ↦ V.col i s j) (c' j) (α i) := fun j ↦
    (coordCLM m j).hasFDerivAt.comp_hasDerivAt (α i) hcol
  have hvec :
      HasDerivAt
        (fun s ↦ Matrix.vecMulVec (V.col i s) (V.col i s))
        (Matrix.vecMulVec c' (fun j ↦ V.wrenchMat α j i) +
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) c') (α i) := by
    refine hasDerivAt_matrix_of_entry fun j l ↦ ?_
    simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, wrenchMat_apply] using
      (hcoord j).fun_mul (hcoord l)
  let C : Matrix (Fin m) (Fin m) ℝ :=
    ∑ k ∈ Finset.univ.erase i,
      (4 * V.psi k (v k)) •
        Matrix.vecMulVec (fun j ↦ V.col k (α k) j) (fun j ↦ V.col k (α k) j)
  have hmain := (hvec.const_smul (4 * V.psi i (v i))).add_const C
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [C]
  rw [coMetric_eq_sum_vecMulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [wrenchMat_apply, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Coordinate partial derivative of $D(v,\alpha)$ with respect to tilt angle $\alpha_i$:
$\partial D / \partial \alpha_i =
4\psi_i(v_i)(A'_{\bullet i} A_{\bullet i}^\top + A_{\bullet i} A'^{\top}_{\bullet i})$. -/
theorem hasDerivAt_coMetric_alpha {V : ArticulatedMultirotor m n}
    (v : Fin n → ℝ) {α : Fin n → ℝ} {i : Fin n}
    (hcol : DifferentiableAt ℝ (V.col i) (α i)) :
    HasDerivAt (fun s ↦ V.coMetric v (Function.update α i s))
      ((4 * V.psi i (v i)) •
        (Matrix.vecMulVec (fun j ↦ V.wrenchMatDeriv α j i) (fun j ↦ V.wrenchMat α j i) +
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMatDeriv α j i)))
      (α i) := by
  have hcol' : HasDerivAt (V.col i) (fun j ↦ V.wrenchMatDeriv α j i) (α i) := by
    simpa [wrenchMatDeriv_apply] using hcol.hasDerivAt
  exact V.hasDerivAt_coMetric_alpha_of_hasDerivAt v hcol'

/-- Closed-form `deriv` identity for $s \mapsto D(v, \mathrm{update}(\alpha,i,s))$ at $\alpha_i$. -/
theorem deriv_coMetric_alpha {V : ArticulatedMultirotor m n}
    (v : Fin n → ℝ) {α : Fin n → ℝ} {i : Fin n}
    (hcol : DifferentiableAt ℝ (V.col i) (α i)) :
    deriv (fun s ↦ V.coMetric v (Function.update α i s)) (α i) =
      (4 * V.psi i (v i)) •
        (Matrix.vecMulVec (fun j ↦ V.wrenchMatDeriv α j i) (fun j ↦ V.wrenchMat α j i) +
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMatDeriv α j i)) :=
  (V.hasDerivAt_coMetric_alpha v hcol).deriv

end CoMetricPartials

section ReadinessGradients

/-- Closed-form spin gradient vector $\nabla_v L(v,\alpha) \in \mathbb{R}^n$ with coordinates
$4\psi_i'(v_i) s_i$. -/
noncomputable def gradVReadiness (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 4 * V.psiDeriv i (v i) * V.rotorLeverage v α i

/-- Defining equation for `gradVReadiness`. -/
theorem gradVReadiness_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.gradVReadiness v α = fun i ↦ 4 * V.psiDeriv i (v i) * V.rotorLeverage v α i :=
  Eq.refl _

@[simp, grind =]
theorem gradVReadiness_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.gradVReadiness v α i = 4 * V.psiDeriv i (v i) * V.rotorLeverage v α i :=
  Eq.refl _

/-- Closed-form tilt gradient vector $\nabla_\alpha L(v,\alpha) \in \mathbb{R}^n$ with coordinates
$8\psi_i(v_i) c_i$. -/
noncomputable def gradAlphaReadiness (V : ArticulatedMultirotor m n)
    (v α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 8 * V.psi i (v i) * V.tiltCrossLeverage v α i

/-- Defining equation for `gradAlphaReadiness`. -/
theorem gradAlphaReadiness_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.gradAlphaReadiness v α = fun i ↦ 8 * V.psi i (v i) * V.tiltCrossLeverage v α i :=
  Eq.refl _

@[simp, grind =]
theorem gradAlphaReadiness_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.gradAlphaReadiness v α i = 8 * V.psi i (v i) * V.tiltCrossLeverage v α i :=
  Eq.refl _

/-- Coordinate partial derivative of the readiness level $L(v,\alpha)$ with respect to rotor spin
rate $v_i$ when $D(v,\alpha) \succ 0$: $\partial L / \partial v_i = 4\psi_i'(v_i) s_i$. -/
theorem hasDerivAt_readinessLevel_v {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    HasDerivAt (fun t ↦ V.readinessLevel (Function.update v i t) α)
      (4 * V.psiDeriv i (v i) * V.rotorLeverage v α i) (v i) := by
  have hpos : 0 < (V.coMetric (Function.update v i (v i)) α).det := by
    simpa only [Function.update_eq_self] using hD.det_pos
  have hlog := hasDerivAt_log_det (V.hasDerivAt_coMetric_v v α i) hpos
  simp only [Function.update_eq_self, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_vecMulVec, ← rotorLeverage_def] at hlog
  simpa only [readinessLevel_def] using hlog

/-- `HasDerivAt` form of $\partial L / \partial v_i$ expressed via `gradVReadiness`. -/
theorem hasDerivAt_readinessLevel_v_eq_gradVReadiness {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    HasDerivAt (fun t ↦ V.readinessLevel (Function.update v i t) α)
      (V.gradVReadiness v α i) (v i) := by
  rw [gradVReadiness_apply]
  exact V.hasDerivAt_readinessLevel_v hD i

/-- Closed-form `deriv` identity $\partial L / \partial v_i = 4\psi_i'(v_i) s_i$. -/
theorem deriv_readinessLevel_v {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    deriv (fun t ↦ V.readinessLevel (Function.update v i t) α) (v i) =
      4 * V.psiDeriv i (v i) * V.rotorLeverage v α i :=
  (V.hasDerivAt_readinessLevel_v hD i).deriv

/-- Coordinate partial derivative of $L(v,\alpha)$ with respect to $\alpha_i$ when
$D(v,\alpha) \succ 0$, given an explicit derivative $c'$ of the $i$-th wrench-map column. -/
theorem hasDerivAt_readinessLevel_alpha_of_hasDerivAt {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} {i : Fin n} {c' : Fin m → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : HasDerivAt (V.col i) c' (α i)) :
    HasDerivAt (fun s ↦ V.readinessLevel v (Function.update α i s))
      (8 * V.psi i (v i) * ((fun j ↦ V.wrenchMat α j i) ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ c')))
      (α i) := by
  have hpos : 0 < (V.coMetric v (Function.update α i (α i))).det := by
    simpa only [Function.update_eq_self] using hD.det_pos
  have hlog := hasDerivAt_log_det (V.hasDerivAt_coMetric_alpha_of_hasDerivAt v hcol) hpos
  have htr :
      ((V.coMetric v α)⁻¹ *
        ((4 * V.psi i (v i)) •
          (Matrix.vecMulVec c' (fun j ↦ V.wrenchMat α j i) +
            Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) c'))).trace =
        8 * V.psi i (v i) * ((fun j ↦ V.wrenchMat α j i) ⬝ᵥ ((V.coMetric v α)⁻¹ *ᵥ c')) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, Matrix.trace_add,
      trace_mul_vecMulVec, trace_mul_vecMulVec,
      dotProduct_inv_coMetric_comm V v α (fun j ↦ V.wrenchMat α j i) c']
    ring
  simp only [Function.update_eq_self] at hlog
  rw [htr] at hlog
  simpa only [readinessLevel_def] using hlog

/-- Coordinate partial derivative of the readiness level $L(v,\alpha)$ with respect to tilt angle
$\alpha_i$ when $D(v,\alpha) \succ 0$: $\partial L / \partial \alpha_i = 8\psi_i(v_i) c_i$. -/
theorem hasDerivAt_readinessLevel_alpha {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    {i : Fin n} (hD : (V.coMetric v α).PosDef) (hcol : DifferentiableAt ℝ (V.col i) (α i)) :
    HasDerivAt (fun s ↦ V.readinessLevel v (Function.update α i s))
      (8 * V.psi i (v i) * V.tiltCrossLeverage v α i) (α i) := by
  have hcol' : HasDerivAt (V.col i) (fun j ↦ V.wrenchMatDeriv α j i) (α i) := by
    simpa [wrenchMatDeriv_apply] using hcol.hasDerivAt
  rw [tiltCrossLeverage_def]
  exact V.hasDerivAt_readinessLevel_alpha_of_hasDerivAt hD hcol'

/-- `HasDerivAt` form of $\partial L / \partial \alpha_i$ expressed via `gradAlphaReadiness`. -/
theorem hasDerivAt_readinessLevel_alpha_eq_gradAlphaReadiness {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} {i : Fin n}
    (hD : (V.coMetric v α).PosDef) (hcol : DifferentiableAt ℝ (V.col i) (α i)) :
    HasDerivAt (fun s ↦ V.readinessLevel v (Function.update α i s))
      (V.gradAlphaReadiness v α i) (α i) := by
  rw [gradAlphaReadiness_apply]
  exact V.hasDerivAt_readinessLevel_alpha hD hcol

/-- Closed-form `deriv` identity $\partial L / \partial \alpha_i = 8\psi_i(v_i) c_i$. -/
theorem deriv_readinessLevel_alpha {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ} {i : Fin n}
    (hD : (V.coMetric v α).PosDef) (hcol : DifferentiableAt ℝ (V.col i) (α i)) :
    deriv (fun s ↦ V.readinessLevel v (Function.update α i s)) (α i) =
      8 * V.psi i (v i) * V.tiltCrossLeverage v α i :=
  (V.hasDerivAt_readinessLevel_alpha hD hcol).deriv

/-- Continuous linear functional $dv \mapsto \nabla_v L(v,\alpha)^\top dv$ on $\mathbb{R}^n$. -/
noncomputable def gradVReadinessCLM (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, V.gradVReadiness v α i • ContinuousLinearMap.proj i

/-- Defining equation for `gradVReadinessCLM`. -/
theorem gradVReadinessCLM_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.gradVReadinessCLM v α = ∑ i : Fin n, V.gradVReadiness v α i • ContinuousLinearMap.proj i :=
  Eq.refl _

@[simp, grind =]
theorem gradVReadinessCLM_apply (V : ArticulatedMultirotor m n) (v α dv : Fin n → ℝ) :
    V.gradVReadinessCLM v α dv = V.gradVReadiness v α ⬝ᵥ dv := by
  simp [gradVReadinessCLM_def, dotProduct]

/-- Continuous linear functional $d\alpha \mapsto \nabla_\alpha L(v,\alpha)^\top d\alpha$ on
$\mathbb{R}^n$. -/
noncomputable def gradAlphaReadinessCLM (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, V.gradAlphaReadiness v α i • ContinuousLinearMap.proj i

/-- Defining equation for `gradAlphaReadinessCLM`. -/
theorem gradAlphaReadinessCLM_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.gradAlphaReadinessCLM v α =
      ∑ i : Fin n, V.gradAlphaReadiness v α i • ContinuousLinearMap.proj i :=
  Eq.refl _

@[simp, grind =]
theorem gradAlphaReadinessCLM_apply (V : ArticulatedMultirotor m n) (v α dα : Fin n → ℝ) :
    V.gradAlphaReadinessCLM v α dα = V.gradAlphaReadiness v α ⬝ᵥ dα := by
  simp [gradAlphaReadinessCLM_def, dotProduct]

/-- Joint Fréchet derivative functional
$(dv, d\alpha) \mapsto \nabla_v L(v,\alpha)^\top dv + \nabla_\alpha L(v,\alpha)^\top d\alpha$
on $(\mathbb{R}^n) \times (\mathbb{R}^n)$. -/
noncomputable def readinessFDerivCLM (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  (V.gradVReadinessCLM v α).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
    (V.gradAlphaReadinessCLM v α).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- Defining equation for `readinessFDerivCLM`. -/
theorem readinessFDerivCLM_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessFDerivCLM v α =
      (V.gradVReadinessCLM v α).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
        (V.gradAlphaReadinessCLM v α).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) :=
  Eq.refl _

@[simp, grind =]
theorem readinessFDerivCLM_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (dp : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.readinessFDerivCLM v α dp =
      V.gradVReadiness v α ⬝ᵥ dp.1 + V.gradAlphaReadiness v α ⬝ᵥ dp.2 := by
  simp [readinessFDerivCLM_def]

/-- Fréchet derivative of $u \mapsto L(u,\alpha)$ with respect to the spin vector $u$ at fixed tilt
$\alpha$ when $D(v,\alpha) \succ 0$ (requiring no differentiability assumption on `col`). -/
theorem hasFDerivAt_readinessLevel_v {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    HasFDerivAt (fun u ↦ V.readinessLevel u α) (V.gradVReadinessCLM v α) v := by
  let Lentry : Fin m → Fin m → ((Fin n → ℝ) →L[ℝ] ℝ) := fun j l ↦
    ∑ i : Fin n,
      (4 * V.psiDeriv i (v i) * (V.wrenchMat α j i * V.wrenchMat α l i)) • coordCLM n i
  have hentry : ∀ j l : Fin m,
      HasFDerivAt (fun u ↦ V.coMetric u α j l) (Lentry j l) v := fun j l ↦ by
    have hsum :=
      HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ by
        have hpsi : HasFDerivAt (fun u : Fin n → ℝ ↦ V.psi i (u i))
            (V.psiDeriv i (v i) • coordCLM n i) v := by
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
            (V.hasDerivAt_psi i (v i)).comp_hasFDerivAt v (coordCLM n i).hasFDerivAt
        have hterm : HasFDerivAt
            (fun u : Fin n → ℝ ↦ 4 * V.psi i (u i) * (V.wrenchMat α j i * V.wrenchMat α l i))
            ((4 * V.psiDeriv i (v i) * (V.wrenchMat α j i * V.wrenchMat α l i)) •
              coordCLM n i) v := by
          refine ((hpsi.const_mul 4).mul_const
            (V.wrenchMat α j i * V.wrenchMat α l i)).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun du ↦ ?_
          simp only [smul_apply, smul_eq_mul]
          ring
        exact hterm
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Finset.sum_apply, coMetric_eq_sum_vecMulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
  have hco := hasFDerivAt_matrix_of_entry hentry
  have hlog := hasFDerivAt_log_det hco hD.det_pos (g := V.gradVReadinessCLM v α) fun dv ↦ by
    have hD' :
        (∑ j : Fin m, ∑ l : Fin m,
          (Lentry j l).smulRight (Matrix.single j l (1 : ℝ))) dv =
          ∑ i : Fin n,
            (4 * V.psiDeriv i (v i) * dv i) •
              Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i) := by
      ext j l
      rw [sum_smulRight_single_apply]
      simp only [Lentry, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hD', Finset.mul_sum, Matrix.trace_sum, gradVReadinessCLM_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec,
      ← rotorLeverage_def, gradVReadiness_apply]
    ring
  simpa only [readinessLevel_def] using hlog

/-- Directional evaluation of `fderiv` of $u \mapsto L(u,\alpha)$ at $v$. -/
theorem fderiv_readinessLevel_v_apply {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (dv : Fin n → ℝ) :
    fderiv ℝ (fun u ↦ V.readinessLevel u α) v dv = V.gradVReadiness v α ⬝ᵥ dv := by
  rw [(V.hasFDerivAt_readinessLevel_v hD).fderiv, gradVReadinessCLM_apply]

/-- Joint Fréchet derivative of the readiness level $(v,\alpha) \mapsto L(v,\alpha)$ when
$D(v,\alpha) \succ 0$ and each wrench-map column $V.\mathrm{col}_i$ is differentiable at
$\alpha_i$. -/
theorem hasFDerivAt_readinessLevel {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.readinessLevel p.1 p.2)
      (V.readinessFDerivCLM v α) (v, α) := by
  let projV : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ := fun i ↦
    (coordCLM n i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
  let projA : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ := fun i ↦
    (coordCLM n i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
  let Lentry : Fin m → Fin m → (((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ) := fun j l ↦
    ∑ i : Fin n,
      ((4 * V.psiDeriv i (v i) * (V.wrenchMat α j i * V.wrenchMat α l i)) • projV i +
        (4 * V.psi i (v i) *
          (V.wrenchMatDeriv α j i * V.wrenchMat α l i +
            V.wrenchMat α j i * V.wrenchMatDeriv α l i)) • projA i)
  have hentry : ∀ j l : Fin m,
      HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.coMetric p.1 p.2 j l)
        (Lentry j l) (v, α) := fun j l ↦ by
    have hsum :=
      HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ by
        have hpsi0 : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.psi i (p.1 i))
            (V.psiDeriv i (v i) • projV i) (v, α) := by
          simpa only [Function.comp_def, projV, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst'] using
            (V.hasDerivAt_psi i (v i)).comp_hasFDerivAt (v, α) (projV i).hasFDerivAt
        have hpsi : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ 4 * V.psi i (p.1 i))
            ((4 : ℝ) • (V.psiDeriv i (v i) • projV i)) (v, α) :=
          hpsi0.const_mul 4
        have hdj : HasDerivAt (fun s ↦ V.col i s j) (deriv (V.col i) (α i) j) (α i) := by
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
            (coordCLM m j).hasFDerivAt.comp_hasDerivAt (α i) (hcol i).hasDerivAt
        rw [← wrenchMatDeriv_apply] at hdj
        have hcj : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.col i (p.2 i) j)
            (V.wrenchMatDeriv α j i • projA i) (v, α) := by
          simpa only [Function.comp_def, projA, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'] using
            hdj.comp_hasFDerivAt (v, α) (projA i).hasFDerivAt
        have hdl : HasDerivAt (fun s ↦ V.col i s l) (deriv (V.col i) (α i) l) (α i) := by
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
            (coordCLM m l).hasFDerivAt.comp_hasDerivAt (α i) (hcol i).hasDerivAt
        rw [← wrenchMatDeriv_apply] at hdl
        have hcl : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.col i (p.2 i) l)
            (V.wrenchMatDeriv α l i • projA i) (v, α) := by
          simpa only [Function.comp_def, projA, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd'] using
            hdl.comp_hasFDerivAt (v, α) (projA i).hasFDerivAt
        have hprod : HasFDerivAt
            (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
              (4 * V.psi i (p.1 i)) * (V.col i (p.2 i) j * V.col i (p.2 i) l))
            (((4 * V.psiDeriv i (v i) * (V.wrenchMat α j i * V.wrenchMat α l i)) • projV i +
              (4 * V.psi i (v i) *
                (V.wrenchMatDeriv α j i * V.wrenchMat α l i +
                  V.wrenchMat α j i * V.wrenchMatDeriv α l i)) • projA i)) (v, α) := by
          refine (hpsi.fun_mul (hcj.fun_mul hcl)).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun dp ↦ ?_
          simp only [add_apply, smul_apply, smul_eq_mul, wrenchMat_apply]
          ring
        exact hprod
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Finset.sum_apply, coMetric_eq_sum_vecMulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, wrenchMat_apply, smul_eq_mul]
  have hco := hasFDerivAt_matrix_of_entry hentry
  have hlog := hasFDerivAt_log_det hco hD.det_pos (g := V.readinessFDerivCLM v α) fun dp ↦ by
    have hD' :
        (∑ j : Fin m, ∑ l : Fin m,
          (Lentry j l).smulRight (Matrix.single j l (1 : ℝ))) dp =
          ∑ i : Fin n,
            ((4 * V.psiDeriv i (v i) * dp.1 i) •
                Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i) +
              (4 * V.psi i (v i) * dp.2 i) •
                (Matrix.vecMulVec (fun j ↦ V.wrenchMatDeriv α j i) (fun j ↦ V.wrenchMat α j i) +
                  Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i)
                    (fun j ↦ V.wrenchMatDeriv α j i))) := by
      ext j l
      rw [sum_smulRight_single_apply]
      simp only [Lentry, sum_apply, add_apply, smul_apply, projV, projA,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hD', Finset.mul_sum, Matrix.trace_sum, readinessFDerivCLM_apply, dotProduct, dotProduct,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_vecMulVec, ← rotorLeverage_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_add, Matrix.trace_add, trace_mul_vecMulVec, trace_mul_vecMulVec,
      dotProduct_inv_coMetric_comm V v α (fun j ↦ V.wrenchMat α j i)
        (fun j ↦ V.wrenchMatDeriv α j i),
      ← tiltCrossLeverage_def, gradVReadiness_apply, gradAlphaReadiness_apply]
    ring
  simpa only [readinessLevel_def] using hlog

/-- Directional evaluation of `fderiv` of $(v,\alpha) \mapsto L(v,\alpha)$ at $(v,\alpha)$. -/
theorem fderiv_readinessLevel_apply {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i))
    (dp : (Fin n → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.readinessLevel p.1 p.2) (v, α) dp =
      V.gradVReadiness v α ⬝ᵥ dp.1 + V.gradAlphaReadiness v α ⬝ᵥ dp.2 := by
  rw [(V.hasFDerivAt_readinessLevel hD hcol).fderiv, readinessFDerivCLM_apply]

/-- Joint Fréchet derivative of the shifted safety barrier
$(v,\alpha) \mapsto h(v,\alpha) = L(v,\alpha) - \ell_{\min}$. -/
theorem hasFDerivAt_barrier {V : ArticulatedMultirotor m n} (lmin : ℝ) {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i)) :
    HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.barrier lmin p.1 p.2)
      (V.readinessFDerivCLM v α) (v, α) := by
  simpa only [barrier_def] using (V.hasFDerivAt_readinessLevel hD hcol).sub_const lmin

/-- Directional evaluation of `fderiv` of $(v,\alpha) \mapsto h(v,\alpha)$ at $(v,\alpha)$. -/
theorem fderiv_barrier_apply {V : ArticulatedMultirotor m n} (lmin : ℝ) {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α i))
    (dp : (Fin n → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.barrier lmin p.1 p.2) (v, α) dp =
      V.gradVReadiness v α ⬝ᵥ dp.1 + V.gradAlphaReadiness v α ⬝ᵥ dp.2 := by
  rw [(V.hasFDerivAt_barrier lmin hD hcol).fderiv, readinessFDerivCLM_apply]

/-- Chain-rule time derivative of $t \mapsto h(v(t), \alpha(t))$ along any differentiable actuator
state trajectory. -/
theorem hasDerivAt_barrier_comp {V : ArticulatedMultirotor m n} (lmin : ℝ)
    {v α : ℝ → Fin n → ℝ} {v' α' : Fin n → ℝ} {t : ℝ}
    (hD : (V.coMetric (v t) (α t)).PosDef)
    (hcol : ∀ i, DifferentiableAt ℝ (V.col i) (α t i))
    (hv : HasDerivAt v v' t) (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ V.barrier lmin (v s) (α s))
      (V.gradVReadiness (v t) (α t) ⬝ᵥ v' + V.gradAlphaReadiness (v t) (α t) ⬝ᵥ α') t := by
  have hp : HasDerivAt (fun s ↦ (v s, α s)) (v', α') t := HasDerivAt.prodMk hv hα
  have hcomp : HasDerivAt (fun s ↦ V.barrier lmin (v s) (α s))
      (V.readinessFDerivCLM (v t) (α t) (v', α')) t := by
    simpa only [Function.comp_def] using
      (V.hasFDerivAt_barrier lmin hD hcol).comp_hasDerivAt t hp
  rwa [readinessFDerivCLM_apply] at hcomp

end ReadinessGradients

section TraceAndDropout

/-- Trace identity for the capacity-weighted leverage scores: when $D(v,\alpha) \succ 0$,
$\sum_{i=1}^n \sigma_i = \mathrm{tr}(D(v,\alpha)^{-1} D(v,\alpha)) = m$. -/
theorem sum_leverageScore_eq_dim {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    ∑ i : Fin n, V.leverageScore v α i = (m : ℝ) := by
  have hsum :
      ∑ i : Fin n, V.leverageScore v α i =
        ((V.coMetric v α)⁻¹ * V.coMetric v α).trace := by
    calc
      ∑ i : Fin n, V.leverageScore v α i
          = ∑ i : Fin n,
              ((V.coMetric v α)⁻¹ *
                ((4 * V.psi i (v i)) •
                  Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i)
                    (fun j ↦ V.wrenchMat α j i))).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec,
          ← rotorLeverage_def, leverageScore_def]
      _ = ((V.coMetric v α)⁻¹ *
            ∑ i : Fin n,
              (4 * V.psi i (v i)) •
                Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i)
                  (fun j ↦ V.wrenchMat α j i)).trace := by
        rw [← Matrix.trace_sum, ← Finset.mul_sum]
      _ = ((V.coMetric v α)⁻¹ * V.coMetric v α).trace := by
        rw [← coMetric_eq_sum_vecMulVec]
  have hunit : IsUnit (V.coMetric v α).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  rw [hsum, Matrix.nonsing_inv_mul _ hunit, Matrix.trace_one, Fintype.card_fin]

/-- Rotor-dropout readiness co-metric obtained by setting the $i$-th rotor spin rate to $0$. -/
noncomputable def coMetricDropout (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  V.coMetric (Function.update v i 0) α

/-- Defining equation for `coMetricDropout`. -/
theorem coMetricDropout_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.coMetricDropout v α i = V.coMetric (Function.update v i 0) α :=
  Eq.refl _

/-- The rotor-dropout co-metric is positive semidefinite for every state and rotor index. -/
theorem coMetricDropout_posSemidef (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    (V.coMetricDropout v α i).PosSemidef := by
  rw [coMetricDropout_def]
  exact V.coMetric_posSemidef (Function.update v i 0) α

/-- Rank-one subtraction formula for rotor dropout:
$D(\mathrm{update}(v,i,0),\alpha) = D(v,\alpha) - 4\psi_i(v_i) A_{\bullet i} A_{\bullet i}^\top$.
-/
theorem coMetricDropout_eq_sub (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) (i : Fin n) :
    V.coMetricDropout v α i =
      V.coMetric v α -
        (4 * V.psi i (v i)) •
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j i) (fun j ↦ V.wrenchMat α j i) := by
  rw [coMetricDropout_def, coMetric_eq_sum_vecMulVec, coMetric_eq_sum_vecMulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, psi_zero, mul_zero, zero_smul, zero_add]
  have hrest :
      (∑ x ∈ Finset.univ.erase i,
        (4 * V.psi x (Function.update v i 0 x)) •
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j x) (fun j ↦ V.wrenchMat α j x)) =
      ∑ x ∈ Finset.univ.erase i,
        (4 * V.psi x (v x)) •
          Matrix.vecMulVec (fun j ↦ V.wrenchMat α j x) (fun j ↦ V.wrenchMat α j x) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, add_sub_cancel_left]

/-- Rank-one determinant identity for rotor dropout when $D(v,\alpha) \succ 0$:
$\det(D - 4\psi_i(v_i) A_{\bullet i} A_{\bullet i}^\top) = \det(D(v,\alpha))(1 - \sigma_i)$. -/
theorem det_coMetricDropout {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    (V.coMetricDropout v α i).det = (V.coMetric v α).det * (1 - V.leverageScore v α i) := by
  let a : Fin m → ℝ := fun j ↦ V.wrenchMat α j i
  have hsub :
      V.coMetricDropout v α i =
        V.coMetric v α + Matrix.vecMulVec ((- (4 * V.psi i (v i))) • a) a := by
    rw [coMetricDropout_eq_sub, sub_eq_add_neg]
    congr 1
    ext j l
    simp [a, Matrix.vecMulVec_apply, mul_assoc]
  rw [hsub, Matrix.det_add_vecMulVec hD.isUnit]
  congr 1
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, a, ← rotorLeverage_def,
    leverageScore_def]
  ring

/-- Every rotor's capacity-weighted leverage score satisfies $\sigma_i \le 1$ whenever
$D(v,\alpha) \succ 0$. -/
theorem leverageScore_le_one {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    V.leverageScore v α i ≤ 1 := by
  have hdet_nonneg : 0 ≤ (V.coMetricDropout v α i).det :=
    (V.coMetricDropout_posSemidef v α i).det_nonneg
  rw [V.det_coMetricDropout hD i] at hdet_nonneg
  have h1 : 0 ≤ 1 - V.leverageScore v α i :=
    nonneg_of_mul_nonneg_right hdet_nonneg hD.det_pos
  linarith

/-- When $D(v,\alpha) \succ 0$, strict inequality $\sigma_i < 1$ holds if and only if the
post-dropout co-metric $D(\mathrm{update}(v,i,0),\alpha)$ remains positive definite. -/
theorem leverageScore_lt_one_iff_posDef_coMetricDropout {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    V.leverageScore v α i < 1 ↔ (V.coMetricDropout v α i).PosDef := by
  rw [(V.coMetricDropout_posSemidef v α i).posDef_iff_det_ne_zero, V.det_coMetricDropout hD i,
    mul_ne_zero_iff]
  constructor
  · intro hlt
    exact ⟨hD.det_pos.ne', sub_ne_zero.mpr hlt.ne'⟩
  · rintro ⟨_, hsub⟩
    have hle : V.leverageScore v α i ≤ 1 := V.leverageScore_le_one hD i
    exact lt_of_le_of_ne hle (fun heq ↦ hsub (sub_eq_zero.mpr heq.symm))

/-- Essential-rotor characterization: when $D(v,\alpha) \succ 0$, $\sigma_i = 1$ holds if and only
if losing rotor $i$ destroys positive definiteness of the readiness co-metric. -/
theorem leverageScore_eq_one_iff_not_posDef_dropout {V : ArticulatedMultirotor m n}
    {v α : Fin n → ℝ} (hD : (V.coMetric v α).PosDef) (i : Fin n) :
    V.leverageScore v α i = 1 ↔ ¬ (V.coMetricDropout v α i).PosDef := by
  rw [← V.leverageScore_lt_one_iff_posDef_coMetricDropout hD i]
  have hle : V.leverageScore v α i ≤ 1 := V.leverageScore_le_one hD i
  exact ⟨fun heq hlt ↦ hlt.ne heq, fun hnot ↦ le_antisymm hle (not_lt.mp hnot)⟩

/-- Nonnegativity of the dropout gap $\Delta_i = -\ln(1-\sigma_i)$ whenever both pre- and
post-dropout co-metrics are positive definite. -/
theorem dropoutGap_nonneg {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) {i : Fin n} (hdrop : (V.coMetricDropout v α i).PosDef) :
    0 ≤ V.dropoutGap v α i := by
  have hlt : V.leverageScore v α i < 1 :=
    (V.leverageScore_lt_one_iff_posDef_coMetricDropout hD i).mpr hdrop
  have hnn : 0 ≤ V.leverageScore v α i := V.leverageScore_nonneg v α i
  rw [dropoutGap_def, neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith)

/-- Exact readiness drop upon losing rotor $i$: when $D(v,\alpha) \succ 0$ and the post-dropout
co-metric remains positive definite,
$L(v,\alpha) - L(\mathrm{update}(v,i,0),\alpha) = \Delta_i$. -/
theorem readinessLevel_sub_dropout_eq_dropoutGap {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) {i : Fin n} (hdrop : (V.coMetricDropout v α i).PosDef) :
    V.readinessLevel v α - V.readinessLevel (Function.update v i 0) α = V.dropoutGap v α i := by
  have hlt : V.leverageScore v α i < 1 :=
    (V.leverageScore_lt_one_iff_posDef_coMetricDropout hD i).mpr hdrop
  have hsub_pos : 0 < 1 - V.leverageScore v α i := sub_pos.mpr hlt
  rw [readinessLevel_def, readinessLevel_def, ← coMetricDropout_def, V.det_coMetricDropout hD i,
    Real.log_mul hD.det_pos.ne' hsub_pos.ne', dropoutGap_def]
  ring

end TraceAndDropout

section UniformAndOptimalSpin

/-- On a platform with equal leverage scores across all $n$ rotors and $D(v,\alpha) \succ 0$, each
rotor carries fraction $\sigma_i = m / n$ of the readiness volume. -/
theorem leverageScore_eq_div_of_uniform {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef)
    (hunif : ∀ i j, V.leverageScore v α i = V.leverageScore v α j) (i : Fin n) :
    V.leverageScore v α i = (m : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hsum : ∑ j : Fin n, V.leverageScore v α j = (n : ℝ) * V.leverageScore v α i := by
    calc
      ∑ j : Fin n, V.leverageScore v α j = ∑ _j : Fin n, V.leverageScore v α i :=
        Finset.sum_congr rfl fun j _ ↦ hunif j i
      _ = (n : ℝ) * V.leverageScore v α i := by simp
  rw [V.sum_leverageScore_eq_dim hD] at hsum
  exact eq_div_of_mul_eq hn_pos.ne' (by linarith)

/-- On an overactuated ($m < n$) platform with equal leverage scores and $D(v,\alpha) \succ 0$, the
rotor dropout gap equals $\Delta_i = \ln(n / (n - m))$. -/
theorem dropoutGap_eq_log_of_uniform {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) (hmn : m < n)
    (hunif : ∀ i j, V.leverageScore v α i = V.leverageScore v α j) (i : Fin n) :
    V.dropoutGap v α i = Real.log ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have h1 : 1 - V.leverageScore v α i = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
    rw [V.leverageScore_eq_div_of_uniform hD hunif i]
    field_simp
  rw [dropoutGap_def, h1, ← Real.log_inv, inv_div]

/-- At the per-rotor optimal readiness spin speed vector $v^\star$, the spin readiness gradient
$\nabla_v L(v^\star, \alpha)$ vanishes identically. -/
theorem gradVReadiness_vStarVec {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (α : Fin n → ℝ) :
    V.gradVReadiness V.vStarVec α = 0 := by
  ext i
  rw [gradVReadiness_apply, vStarVec_apply, Pi.zero_apply,
    V.psiDeriv_vStar (hV.tauBar_pos i).le (hV.drag_pos i)]
  ring

/-- Pointwise relation $\psi_i(v_i) (\nabla_v L)_i = \psi_i'(v_i) \sigma_i$ connecting the spin
gradient and the capacity-weighted leverage score. -/
theorem psi_mul_gradVReadiness_apply (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (i : Fin n) :
    V.psi i (v i) * V.gradVReadiness v α i = V.psiDeriv i (v i) * V.leverageScore v α i := by
  rw [gradVReadiness_apply, leverageScore_def]
  ring

private lemma psi_eq_of_uniform_params {V : ArticulatedMultirotor m n}
    (hjm : ∀ i j, V.jm i = V.jm j) (hb : ∀ i j, V.drag i = V.drag j)
    (hτ : ∀ i j, V.tauBar i = V.tauBar j) (c : ℝ) (i j : Fin n) :
    V.psi i c = V.psi j c := by
  rw [psi_def, psi_def, aBar_def, aBar_def, hjm i j, hb i j, hτ i j]

private lemma psiDeriv_eq_of_uniform_params {V : ArticulatedMultirotor m n}
    (hjm : ∀ i j, V.jm i = V.jm j) (hb : ∀ i j, V.drag i = V.drag j)
    (hτ : ∀ i j, V.tauBar i = V.tauBar j) (c : ℝ) (i j : Fin n) :
    V.psiDeriv i c = V.psiDeriv j c := by
  rw [psiDeriv_def, psiDeriv_def, aBar_def, aBar_def, hjm i j, hb i j, hτ i j]

/-- When all rotors have identical physical motor parameters, share a common spin speed $c$, and
have equal rotor leverages $s_i$, the spin gradient $\nabla_v L$ is a scalar multiple of the
all-ones vector. -/
theorem gradVReadiness_eq_smul_ones_of_uniform {V : ArticulatedMultirotor m n}
    (hjm : ∀ i j, V.jm i = V.jm j) (hb : ∀ i j, V.drag i = V.drag j)
    (hτ : ∀ i j, V.tauBar i = V.tauBar j) (c : ℝ) (α : Fin n → ℝ)
    (hs : ∀ i j, V.rotorLeverage (fun _ ↦ c) α i = V.rotorLeverage (fun _ ↦ c) α j) :
    ∃ κ : ℝ, V.gradVReadiness (fun _ ↦ c) α = κ • (fun _ ↦ (1 : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i
  · let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨4 * V.psiDeriv i₀ c * V.rotorLeverage (fun _ ↦ c) α i₀, ?_⟩
    ext i
    rw [gradVReadiness_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      psiDeriv_eq_of_uniform_params hjm hb hτ c i i₀, hs i i₀]

/-- When $D \succ 0$ ($m > 0$), all rotors have identical physical motor parameters at a shared
spin speed $c$, and all leverage scores $\sigma_i$ are equal, the spin gradient $\nabla_v L$ is a
scalar multiple of the all-ones vector. -/
theorem gradVReadiness_eq_smul_ones_of_uniform_score {V : ArticulatedMultirotor m n}
    (hm : 0 < m) (hjm : ∀ i j, V.jm i = V.jm j) (hb : ∀ i j, V.drag i = V.drag j)
    (hτ : ∀ i j, V.tauBar i = V.tauBar j) {c : ℝ} {α : Fin n → ℝ}
    (hD : (V.coMetric (fun _ ↦ c) α).PosDef)
    (hσ : ∀ i j, V.leverageScore (fun _ ↦ c) α i = V.leverageScore (fun _ ↦ c) α j) :
    ∃ κ : ℝ, V.gradVReadiness (fun _ ↦ c) α = κ • (fun _ ↦ (1 : ℝ)) := by
  have hn : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
    subst hn0
    have hsum := V.sum_leverageScore_eq_dim hD
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    linarith
  let i₀ : Fin n := ⟨0, hn⟩
  have hσ0 : V.leverageScore (fun _ ↦ c) α i₀ = (m : ℝ) / (n : ℝ) :=
    V.leverageScore_eq_div_of_uniform hD hσ i₀
  have hσ_pos : 0 < V.leverageScore (fun _ ↦ c) α i₀ := by
    rw [hσ0]
    exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hpsi_ne : V.psi i₀ c ≠ 0 := by
    intro hz
    rw [leverageScore_def, hz] at hσ_pos
    norm_num at hσ_pos
  refine ⟨(V.psiDeriv i₀ c / V.psi i₀ c) * V.leverageScore (fun _ ↦ c) α i₀, ?_⟩
  ext i
  have hpsi_i : V.psi i c = V.psi i₀ c := psi_eq_of_uniform_params hjm hb hτ c i i₀
  have hpsi'_i : V.psiDeriv i c = V.psiDeriv i₀ c :=
    psiDeriv_eq_of_uniform_params hjm hb hτ c i i₀
  have hrel := V.psi_mul_gradVReadiness_apply (fun _ ↦ c) α i
  rw [hpsi_i, hpsi'_i, hσ i i₀] at hrel
  rw [Pi.smul_apply, smul_eq_mul, mul_one]
  exact mul_left_cancel₀ hpsi_ne (by
    calc
      V.psi i₀ c * V.gradVReadiness (fun _ ↦ c) α i
          = V.psiDeriv i₀ c * V.leverageScore (fun _ ↦ c) α i₀ := hrel
      _ = V.psi i₀ c * ((V.psiDeriv i₀ c / V.psi i₀ c) * V.leverageScore (fun _ ↦ c) α i₀) := by
          field_simp)

end UniformAndOptimalSpin

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
