module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Smee, Fred Roosta, "Primal-Dual
   Inexact Newton-MR for Nonconvex Optimization with Equality Constraints", arXiv:2609.09683,
   https://arxiv.org/abs/2609.09683v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09683.Basic
public import Papers.arxiv_2609_09683.ProjectedCR
public import Papers.arxiv_2609_09683.RangeFinder

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Indirect Primal-Dual Inexact Newton-MR: Algorithm 4 State-Space Setup

Formalization of Algorithm 4 (`alg:indirect primal-dual algorithm`) hyperparameters, adaptive
merit penalty update, indirect tangent and combined search directions, Armijo line search, and
outer trajectory `indirectIter` from Section 4 (`sec:indirect normal approach`) of Oscar Smee and
Fred Roosta, *Primal-Dual Inexact Newton-MR for Nonconvex Optimization with Equality Constraints*
(`arXiv:2609.09683v1`), building on `ProjectedCR.lean` and `RangeFinder.lean`:

1. **Hyperparameters (`IndirectParams`, `IndirectParams.IsAdmissible`)**: tolerances
   $\varepsilon_c, \varepsilon_p, \tau_{\mathrm{norm}}, \tau_{\mathrm{null}}, \rho, \eta, \theta \in
   (0, 1)$ and $\tau_{\tan}, \sigma, \pi_{-1} > 0$, with projection lemmas.
2. **Algorithm 4 step primitives and trajectory (`indirectIter`)**: trial and updated penalty
   `indirectMeritTrial` / `indirectMeritParam`, tangent step `indirectTangentStep`, search
   direction `indirectSearchDir`, backtracking exponent `indirectBacktrackExp`, step size
   `indirectStepSize`, outer transition `indirectStateStep`, trajectory `indirectIter`, and penalty
   monotonicity `indirectIter_pi_mono`.

## Main declarations

- **Hyperparameters**: `IndirectParams`, `IndirectParams.IsAdmissible`,
  `IndirectParams.isAdmissible_def`, `IndirectParams.isAdmissible_iff`.
- **Penalty & directions**: `indirectMeritTrial`, `indirectMeritTrial_def`,
  `indirectMeritTrial_apply`, `indirectMeritTrial_zero`,
  `inner_le_one_sub_mul_norm_of_ge_indirectMeritTrial`, `indirectMeritParam`,
  `indirectMeritParam_def`, `indirectMeritParam_apply`, `indirectTangentStep`,
  `indirectTangentStep_def`, `indirectTangentStep_apply`, `indirectSearchDir`,
  `indirectSearchDir_def`, `indirectSearchDir_apply`.
- **Line search & trajectory**: `indirectBacktrackExp`, `indirectBacktrackExp_def`,
  `indirectBacktrackExp_apply`, `indirectStepSize`, `indirectStepSize_def`,
  `indirectStepSize_apply`, `indirectStateStep`, `indirectStateStep_def`,
  `indirectStateStep_of_terminated`, `indirectStateStep_of_not_terminated`, `indirectIter`,
  `indirectIter_zero`, `indirectIter_succ`, `indirectIter_pi_mono`.

## Source correspondence

- Section 4.1:
  `IndirectParams`, `indirectMeritTrial`, `indirectMeritParam`, `indirectTangentStep`,
  `indirectSearchDir`, `indirectStepSize`, `indirectStateStep`, `indirectIter`.
- Section 4.2:
  `inner_le_one_sub_mul_norm_of_ge_indirectMeritTrial`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_09683

/-! ### 1. Algorithm 4: Indirect Primal-Dual Newton-MR Setup -/

section IndirectAlgorithmDefs

/-- Hyperparameters for the indirect primal-dual inexact Newton-MR method. -/
@[ext]
structure IndirectParams where
  /-- Primal feasibility tolerance $\varepsilon_c \in (0, 1)$. -/
  eps_c : ℝ
  /-- Primal stationarity tolerance $\varepsilon_p \in (0, 1)$. -/
  eps_p : ℝ
  /-- Tangent CR normal-equation relative tolerance $\tau_{\tan} > 0$. -/
  tau_tan : ℝ
  /-- Inexact normal-step relative residual tolerance $\tau_{\mathrm{norm}} \in (0, 1)$. -/
  tau_norm : ℝ
  /-- Null-space gradient ratio tolerance $\tau_{\mathrm{null}} \in (0, 1)$. -/
  tau_null : ℝ
  /-- Limited Positive Curvature (LPC) threshold parameter $\sigma > 0$. -/
  sigma : ℝ
  /-- Initial $\ell_2$-merit penalty parameter $\pi_{-1} > 0$. -/
  pi_init : ℝ
  /-- Merit-update decrease parameter $\rho \in (0, 1)$. -/
  rho : ℝ
  /-- Armijo sufficient-decrease parameter $\eta \in (0, 1)$. -/
  eta : ℝ
  /-- Line-search backtracking factor $\theta \in (0, 1)$. -/
  theta : ℝ

/-- Admissibility conditions for indirect primal-dual hyperparameters:
$\varepsilon_c, \varepsilon_p, \tau_{\mathrm{norm}}, \tau_{\mathrm{null}}, \rho, \eta, \theta \in
(0, 1)$ and $\tau_{\tan}, \sigma, \pi_{-1} > 0$. -/
def IndirectParams.IsAdmissible (P : IndirectParams) : Prop :=
  0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧ 0 < P.tau_tan ∧
    0 < P.tau_norm ∧ P.tau_norm < 1 ∧ 0 < P.tau_null ∧ P.tau_null < 1 ∧
    0 < P.sigma ∧ 0 < P.pi_init ∧ 0 < P.rho ∧ P.rho < 1 ∧
    0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1

/-- Definitional unfolding of `IndirectParams.IsAdmissible`. -/
theorem IndirectParams.isAdmissible_def (P : IndirectParams) :
    P.IsAdmissible =
      (0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧ 0 < P.tau_tan ∧
        0 < P.tau_norm ∧ P.tau_norm < 1 ∧ 0 < P.tau_null ∧ P.tau_null < 1 ∧
        0 < P.sigma ∧ 0 < P.pi_init ∧ 0 < P.rho ∧ P.rho < 1 ∧
        0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1) := rfl

/-- Characterization of `IndirectParams.IsAdmissible`. -/
@[simp, grind =] theorem IndirectParams.isAdmissible_iff (P : IndirectParams) :
    P.IsAdmissible ↔
      0 < P.eps_c ∧ P.eps_c < 1 ∧ 0 < P.eps_p ∧ P.eps_p < 1 ∧ 0 < P.tau_tan ∧
        0 < P.tau_norm ∧ P.tau_norm < 1 ∧ 0 < P.tau_null ∧ P.tau_null < 1 ∧
        0 < P.sigma ∧ 0 < P.pi_init ∧ 0 < P.rho ∧ P.rho < 1 ∧
        0 < P.eta ∧ P.eta < 1 ∧ 0 < P.theta ∧ P.theta < 1 := Iff.rfl

/-- Positivity of $\varepsilon_c$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eps_c_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.eps_c := h.1
/-- Upper bound $\varepsilon_c < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eps_c_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.eps_c < 1 := h.2.1
/-- Positivity of $\varepsilon_p$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eps_p_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.eps_p := h.2.2.1
/-- Upper bound $\varepsilon_p < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eps_p_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.eps_p < 1 := h.2.2.2.1
/-- Positivity of $\tau_{\tan}$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.tau_tan_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.tau_tan := h.2.2.2.2.1
/-- Positivity of $\tau_{\mathrm{norm}}$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.tau_norm_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.tau_norm := h.2.2.2.2.2.1
/-- Upper bound $\tau_{\mathrm{norm}} < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.tau_norm_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.tau_norm < 1 := h.2.2.2.2.2.2.1
/-- Positivity of $\tau_{\mathrm{null}}$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.tau_null_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.tau_null := h.2.2.2.2.2.2.2.1
/-- Upper bound $\tau_{\mathrm{null}} < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.tau_null_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.tau_null < 1 := h.2.2.2.2.2.2.2.2.1
/-- Positivity of $\sigma$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.sigma_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.sigma := h.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\pi_{-1}$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.pi_init_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.pi_init := h.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\rho$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.rho_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.rho := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\rho < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.rho_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.rho < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\eta$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eta_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.eta := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\eta < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.eta_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.eta < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $\theta$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.theta_pos {P : IndirectParams} (h : P.IsAdmissible) :
    0 < P.theta := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\theta < 1$ for admissible indirect parameters. -/
theorem IndirectParams.IsAdmissible.theta_lt_one {P : IndirectParams} (h : P.IsAdmissible) :
    P.theta < 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

variable {d c_dim : ℕ}

/-- Trial merit parameter $\pi_k^{\mathrm{trial}} =
\frac{\langle \nabla f(x), v \rangle}{(1 - \rho)\gamma_{\mathrm{norm}}\|c(x)\|_2}$
for the indirect step, returning $0$ if $c(x) = 0$. -/
noncomputable def indirectMeritTrial (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho tau_norm : ℝ) : ℝ :=
  if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * (1 - tau_norm) * ‖cx‖)

/-- Definitional unfolding of `indirectMeritTrial`. -/
theorem indirectMeritTrial_def (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho tau_norm : ℝ) :
    indirectMeritTrial gradf v cx rho tau_norm =
      if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * (1 - tau_norm) * ‖cx‖) := rfl

/-- Evaluation formula for `indirectMeritTrial`. -/
@[simp, grind =] theorem indirectMeritTrial_apply (gradf v : EuclideanSpace ℝ (Fin d))
    (cx : EuclideanSpace ℝ (Fin c_dim)) (rho tau_norm : ℝ) :
    indirectMeritTrial gradf v cx rho tau_norm =
      if cx = 0 then 0 else ⟪gradf, v⟫_ℝ / ((1 - rho) * (1 - tau_norm) * ‖cx‖) := rfl

/-- When `cx = 0`, `indirectMeritTrial` vanishes. -/
theorem indirectMeritTrial_zero (gradf v : EuclideanSpace ℝ (Fin d)) (rho tau_norm : ℝ) :
    indirectMeritTrial gradf v (0 : EuclideanSpace ℝ (Fin c_dim)) rho tau_norm = 0 := by simp

/-- Merit parameter inequality for the inexact normal step: when `rho < 1`,
`tau_norm < 1`, `cx ≠ 0`, and
`pi ≥ updateMeritParam pi_prev (indirectMeritTrial gradf v cx rho tau_norm)`, we have
`⟪gradf, v⟫_ℝ ≤ (1 - rho) * (1 - tau_norm) * pi * ‖cx‖`. -/
theorem inner_le_one_sub_mul_norm_of_ge_indirectMeritTrial
    {gradf v : EuclideanSpace ℝ (Fin d)} {cx : EuclideanSpace ℝ (Fin c_dim)}
    {rho tau_norm pi_prev pi : ℝ} (hrho : rho < 1) (htau : tau_norm < 1) (hcx : cx ≠ 0)
    (hpi : updateMeritParam pi_prev (indirectMeritTrial gradf v cx rho tau_norm) ≤ pi) :
    ⟪gradf, v⟫_ℝ ≤ (1 - rho) * (1 - tau_norm) * pi * ‖cx‖ := by
  have htrial : indirectMeritTrial gradf v cx rho tau_norm ≤ pi :=
    (le_updateMeritParam_right pi_prev _).trans hpi
  simp only [indirectMeritTrial_apply, hcx, ↓reduceIte] at htrial
  have hden : 0 < (1 - rho) * (1 - tau_norm) * ‖cx‖ :=
    mul_pos (mul_pos (sub_pos.mpr hrho) (sub_pos.mpr htau)) (norm_pos_iff.mpr hcx)
  have hmul := (div_le_iff₀ hden).mp htrial
  linarith [hmul.trans_eq (by ring :
    pi * ((1 - rho) * (1 - tau_norm) * ‖cx‖) = (1 - rho) * (1 - tau_norm) * pi * ‖cx‖)]

/-- Updated merit penalty parameter $\pi_k = \max\{\pi_k^{\mathrm{trial}}, \pi_{\mathrm{prev}}\}$
for the indirect primal-dual step. -/
noncomputable def indirectMeritParam (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) : ℝ :=
  let v := inexactNormalCR (jacobian c x) (c x) P.tau_norm
  updateMeritParam pi_prev (indirectMeritTrial (∇ f x) v (c x) P.rho P.tau_norm)

/-- Definitional unfolding of `indirectMeritParam`. -/
theorem indirectMeritParam_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) :
    indirectMeritParam f c P x pi_prev =
      let v := inexactNormalCR (jacobian c x) (c x) P.tau_norm
      updateMeritParam pi_prev (indirectMeritTrial (∇ f x) v (c x) P.rho P.tau_norm) := rfl

/-- Evaluation formula for `indirectMeritParam`. -/
@[simp, grind =] theorem indirectMeritParam_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (x : EuclideanSpace ℝ (Fin d)) (pi_prev : ℝ) :
    indirectMeritParam f c P x pi_prev =
      updateMeritParam pi_prev
        (indirectMeritTrial (∇ f x) (inexactNormalCR (jacobian c x) (c x) P.tau_norm) (c x)
          P.rho P.tau_norm) := rfl

/-- Indirect tangent search direction $w_k$ given range-finder basis $Z_k$ (`Z_k * Z_kᵀ`) and
dual update `dualUpdate`: $0$ when $\|\hat{P}_k \nabla f_k\|_2 \le \varepsilon_p$, otherwise
computed via `projectedCRIndirect`. -/
noncomputable def indirectTangentStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖ ≤ P.eps_p then 0
  else (projectedCRIndirect (lagrangianHessian f c x (dualUpdate x))
    (jacobian c x) Z (∇ f x) pi_k P.sigma P.tau_tan P.tau_null).1

/-- Definitional unfolding of `indirectTangentStep`. -/
theorem indirectTangentStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectTangentStep f c P dualUpdate Z x pi_k =
      if ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖ ≤ P.eps_p then 0
      else (projectedCRIndirect (lagrangianHessian f c x (dualUpdate x))
        (jacobian c x) Z (∇ f x) pi_k P.sigma P.tau_tan P.tau_null).1 := rfl

/-- Evaluation formula for `indirectTangentStep`. -/
@[simp, grind =] theorem indirectTangentStep_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectTangentStep f c P dualUpdate Z x pi_k =
      if ‖(Z * Zᵀ).toEuclideanLin (∇ f x)‖ ≤ P.eps_p then 0
      else (projectedCRIndirect (lagrangianHessian f c x (dualUpdate x))
        (jacobian c x) Z (∇ f x) pi_k P.sigma P.tau_tan P.tau_null).1 := rfl

/-- Combined primal search direction $p_k = v_k + w_k$ in the indirect primal-dual step. -/
noncomputable def indirectSearchDir (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : EuclideanSpace ℝ (Fin d) :=
  inexactNormalCR (jacobian c x) (c x) P.tau_norm +
    indirectTangentStep f c P dualUpdate Z x pi_k

/-- Definitional unfolding of `indirectSearchDir`. -/
theorem indirectSearchDir_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectSearchDir f c P dualUpdate Z x pi_k =
      inexactNormalCR (jacobian c x) (c x) P.tau_norm +
        indirectTangentStep f c P dualUpdate Z x pi_k := rfl

/-- Evaluation formula for `indirectSearchDir`. -/
@[simp, grind =] theorem indirectSearchDir_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectSearchDir f c P dualUpdate Z x pi_k =
      inexactNormalCR (jacobian c x) (c x) P.tau_norm +
        indirectTangentStep f c P dualUpdate Z x pi_k := rfl

/-- Armijo backtracking exponent for the indirect primal-dual step. -/
noncomputable def indirectBacktrackExp (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : ℕ :=
  let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
  Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
    P.theta P.eta (meritDirUpper f c x p_k pi_k)

/-- Definitional unfolding of `indirectBacktrackExp`. -/
theorem indirectBacktrackExp_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectBacktrackExp f c P dualUpdate Z x pi_k =
      let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
      Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
        P.theta P.eta (meritDirUpper f c x p_k pi_k) := rfl

/-- Evaluation formula for `indirectBacktrackExp`. -/
@[simp, grind =] theorem indirectBacktrackExp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectBacktrackExp f c P dualUpdate Z x pi_k =
      let p_k := indirectSearchDir f c P dualUpdate Z x pi_k
      Optimization.backtrackArmijoExp (fun α : ℝ ↦ l2Merit f c pi_k (x + α • p_k))
        P.theta P.eta (meritDirUpper f c x p_k pi_k) := rfl

/-- Backtracking line-search step size $\alpha_k = \theta^{\ell_k}$ for the indirect
primal-dual step. -/
noncomputable def indirectStepSize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) : ℝ :=
  P.theta ^ indirectBacktrackExp f c P dualUpdate Z x pi_k

/-- Definitional unfolding of `indirectStepSize`. -/
theorem indirectStepSize_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectStepSize f c P dualUpdate Z x pi_k =
      P.theta ^ indirectBacktrackExp f c P dualUpdate Z x pi_k := rfl

/-- Evaluation formula for `indirectStepSize`. -/
@[simp, grind =] theorem indirectStepSize_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {k_dim : ℕ} (Z : Matrix (Fin d) (Fin k_dim) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (pi_k : ℝ) :
    indirectStepSize f c P dualUpdate Z x pi_k =
      P.theta ^ indirectBacktrackExp f c P dualUpdate Z x pi_k := rfl

/-- Single outer transition of the indirect primal-dual iteration parameterized by a range-finder
`rangeFinder x_k pi_k` and dual update `dualUpdate`, leaving terminated states fixed. -/
noncomputable def indirectStateStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (st : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ := by
  classical
  exact let pi_k := indirectMeritParam f c P st.1 st.2
    let Z := (rangeFinder st.1 pi_k).2
    if IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) st.1 then st
    else
      let p_k := indirectSearchDir f c P dualUpdate Z st.1 pi_k
      let alpha_k := indirectStepSize f c P dualUpdate Z st.1 pi_k
      (st.1 + alpha_k • p_k, pi_k)

/-- Definitional unfolding of `indirectStateStep`. -/
theorem indirectStateStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (st : EuclideanSpace ℝ (Fin d) × ℝ) :
    indirectStateStep f c P rangeFinder dualUpdate st = by
      classical
      exact let pi_k := indirectMeritParam f c P st.1 st.2
        let Z := (rangeFinder st.1 pi_k).2
        if IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) st.1 then st
        else
          let p_k := indirectSearchDir f c P dualUpdate Z st.1 pi_k
          let alpha_k := indirectStepSize f c P dualUpdate Z st.1 pi_k
          (st.1 + alpha_k • p_k, pi_k) := rfl

/-- `indirectStateStep` leaves already terminated states unchanged. -/
theorem indirectStateStep_of_terminated (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {st : EuclideanSpace ℝ (Fin d) × ℝ}
    (hterm :
      let pi_k := indirectMeritParam f c P st.1 st.2
      let Z := (rangeFinder st.1 pi_k).2
      IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) st.1) :
    indirectStateStep f c P rangeFinder dualUpdate st = st := by
  classical
  simp only [indirectStateStep_def, hterm, ↓reduceIte]

/-- Single-step evaluation of `indirectStateStep` at a non-terminated state. -/
theorem indirectStateStep_of_not_terminated (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    {st : EuclideanSpace ℝ (Fin d) × ℝ}
    (hnot :
      let pi_k := indirectMeritParam f c P st.1 st.2
      let Z := (rangeFinder st.1 pi_k).2
      ¬ IsIndirectTerminated f c P.eps_c P.eps_p (Z * Zᵀ) st.1) :
    indirectStateStep f c P rangeFinder dualUpdate st =
      let pi_k := indirectMeritParam f c P st.1 st.2
      let Z := (rangeFinder st.1 pi_k).2
      let p_k := indirectSearchDir f c P dualUpdate Z st.1 pi_k
      let alpha_k := indirectStepSize f c P dualUpdate Z st.1 pi_k
      (st.1 + alpha_k • p_k, pi_k) := by
  classical
  simp only [indirectStateStep_def, hnot, ↓reduceIte]

/-- Trajectory `(x_k, pi_{k-1})` generated by the indirect primal-dual iteration starting from
`x0` and `P.pi_init`. -/
noncomputable def indirectIter (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (x0, P.pi_init)
  | k + 1 => indirectStateStep f c P rangeFinder dualUpdate
      (indirectIter f c P rangeFinder dualUpdate x0 k)

/-- Base state `indirectIter ... x0 0 = (x0, P.pi_init)`. -/
@[simp, grind =] theorem indirectIter_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    indirectIter f c P rangeFinder dualUpdate x0 0 = (x0, P.pi_init) := rfl

/-- Step recurrence for `indirectIter`. -/
@[simp, grind =] theorem indirectIter_succ (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    indirectIter f c P rangeFinder dualUpdate x0 (k + 1) =
      indirectStateStep f c P rangeFinder dualUpdate
        (indirectIter f c P rangeFinder dualUpdate x0 k) := rfl

/-- Lower bound `P.pi_init ≤ (indirectIter ... k).2` and monotone penalty sequence along
`indirectIter`. -/
theorem indirectIter_pi_mono (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim)) (P : IndirectParams)
    (rangeFinder : EuclideanSpace ℝ (Fin d) → ℝ → Σ k_dim : ℕ, Matrix (Fin d) (Fin k_dim) ℝ)
    (dualUpdate : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c_dim))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, P.pi_init ≤ (indirectIter f c P rangeFinder dualUpdate x0 k).2 ∧
      (indirectIter f c P rangeFinder dualUpdate x0 k).2 ≤
        (indirectIter f c P rangeFinder dualUpdate x0 (k + 1)).2 := by
  classical
  intro k
  have hstep : ∀ n : ℕ, (indirectIter f c P rangeFinder dualUpdate x0 n).2 ≤
      (indirectIter f c P rangeFinder dualUpdate x0 (n + 1)).2 := fun n ↦ by
    let stn := indirectIter f c P rangeFinder dualUpdate x0 n
    let pin := indirectMeritParam f c P stn.1 stn.2
    let Zn := (rangeFinder stn.1 pin).2
    by_cases ht : IsIndirectTerminated f c P.eps_c P.eps_p (Zn * Znᵀ) stn.1
    · rw [indirectIter_succ, indirectStateStep_of_terminated f c P rangeFinder dualUpdate ht]
    · rw [indirectIter_succ, indirectStateStep_of_not_terminated f c P rangeFinder dualUpdate ht]
      exact le_updateMeritParam_left _ _
  induction k with
  | zero => exact ⟨le_rfl, hstep 0⟩
  | succ k ih => exact ⟨ih.1.trans ih.2, hstep (k + 1)⟩

end IndirectAlgorithmDefs

end Papers.arxiv_2609_09683
