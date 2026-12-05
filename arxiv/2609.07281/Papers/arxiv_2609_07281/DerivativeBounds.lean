module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.NestedPLE

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Parametric Derivative Bounds for the Nested Parametric Lyapunov Equation

This module establishes the two-sided Loewner derivative bounds for the nested parametric Lyapunov
equation (PLE) solution $P(\gamma) = Y(\gamma) - X(\gamma)$ from Section III.A and Appendix B of
Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback*, `arXiv:2609.07281v1`):

1. **Norm-independent derivative `Papers.«arxiv-2609.07281».nestedPDeriv` and norm-scope bridges**:
   defines $\mathrm{d}P(\gamma)/\mathrm{d}\gamma$ coordinatewise via the scalar `deriv` operator so
   that its type carries zero `NormedAddCommGroup (Matrix n n ℝ)` dependence, proves symmetry,
   rationality, and continuity on $(0, \infty)$, proves `HasDerivAt (nestedP A B)` with respect to
   the canonical product topology, and provides direct equality bridges to `deriv (nestedP A B) γ`
   under both `Matrix.Norms.Elementwise` and `Matrix.Norms.L2Operator`.
2. **Strict Loewner derivative lower bound**:
   combines the closed-loop sensitivity Lyapunov equations for $\mathrm{d}P/\mathrm{d}\gamma$ and
   $P$, the single-PLE derivative lower bound for $\mathrm{d}X/\mathrm{d}\gamma$, and the trace
   quadratic bound $P B B^{\mathrm{T}} P \le 2 n \gamma P$ to prove
   $2 n \gamma\,\mathrm{d}P/\mathrm{d}\gamma - P > 0$ (hence $\mathrm{d}P/\mathrm{d}\gamma >
   P / (2 n \gamma) > 0$) for all $\gamma > 0$.
3. **Jacobi determinant formula, `log det` trace identity, and rational logarithmic derivative**:
   proves Jacobi's formula $\frac{\mathrm{d}}{\mathrm{d}\gamma}\det M(\gamma) =
   \mathrm{tr}(\mathrm{adj}(M(\gamma)) M'(\gamma))$, defines the normalized symmetric derivative
   $H(\gamma) = 2 n \gamma P(\gamma)^{-1/2} (\mathrm{d}P/\mathrm{d}\gamma) P(\gamma)^{-1/2}$
   (`nestedPH`), proves $H(\gamma) > I_n$ and spectral/trace congruence with
   $2 n \gamma (\mathrm{d}P/\mathrm{d}\gamma) P(\gamma)^{-1}$, identifies
   $\mathrm{tr}(H(\gamma)) = 2 n \gamma \frac{\mathrm{d}}{\mathrm{d}\gamma}\ln\det P(\gamma)$,
   factors the rational determinant $\det P(\gamma) = p(\gamma)/q(\gamma)$ at $\gamma = 0$, proves
   continuity and finite limits of $\gamma \frac{\mathrm{d}}{\mathrm{d}\gamma}\ln\det P(\gamma)$ as
   $\gamma \downarrow 0$ and $\gamma \to \infty$, and deduces finiteness and positivity ($> 1$) of
   the uniform supremum $\delta_{\mathrm{c}}$ (`Papers.«arxiv-2609.07281».nestedPDeltaC`).
4. **Eigenvalue-variance upper bound and pointwise factor $f(\gamma)$**:
   establishes the sharp trace-variance upper bound $\lambda_{\max}(H(\gamma)) \le
   \overline{\delta}_{\mathrm{c}}(\gamma)$ (`nestedPDeltaBar`) across all positive state
   dimensions $n \ge 1$, proves continuity and positivity ($> 1$) of
   $f(\gamma) = \min\{\delta_{\mathrm{c}}, \overline{\delta}_{\mathrm{c}}(\gamma)\}$
   (`nestedPFactor`), and derives the complete chain of Loewner inequalities
   $\frac{P}{2n\gamma} < \frac{\mathrm{d}P}{\mathrm{d}\gamma} \le \frac{f(\gamma)P}{2n\gamma} \le
   \frac{\delta_{\mathrm{c}}P}{2n\gamma}$ in both `nestedPDeriv` and `deriv (nestedP A B)` forms.

## Main declarations

- `nestedPDeriv`, `isSymm_nestedPDeriv`, `hasDerivAt_nestedP`,
  `nestedPDeriv_eq_deriv_elementwise`, `nestedPDeriv_eq_deriv_l2`,
  `isRationalMatrixOn_nestedPDeriv`, `continuousOn_nestedPDeriv`.
- `nestedPDeriv_lyapunov`, `posDef_two_card_smul_nestedPDeriv_sub`,
  `posDef_nestedPDeriv_sub_div`, `posDef_nestedPDeriv`.
- `nestedPH`, `nestedPDeltaC`, `nestedPDeltaBar`,
  `Papers.«arxiv-2609.07281».nestedPFactor`.
- `isSymm_nestedPH`, `posDef_nestedPH_sub_one`, `posDef_nestedPH`,
  `lambdaMax_nestedPH`, `one_lt_lambdaMax_nestedPH`,
  `Papers.«arxiv-2609.07281».lambdaMax_nestedPH_le_trace`.
- `hasDerivAt_det_jacobi`, `hasDerivAt_log_det_nestedP`,
  `Papers.«arxiv-2609.07281».trace_nestedPH`, `Papers.«arxiv-2609.07281».trace_nestedPH_sq`,
  `Papers.«arxiv-2609.07281».trace_two_card_smul_nestedPDeriv_mul_inv_eq_log_det`.
- `Papers.«arxiv-2609.07281».mul_deriv_log_det_nestedP_of_eval_div`,
  `Papers.«arxiv-2609.07281».exists_polynomial_log_deriv_det_nestedP`,
  `Papers.«arxiv-2609.07281».continuousOn_mul_deriv_log_det_nestedP`,
  `Papers.«arxiv-2609.07281».bddAbove_lambdaMax_nestedPDeriv_mul_inv`,
  `Papers.«arxiv-2609.07281».one_lt_nestedPDeltaC`, `Papers.«arxiv-2609.07281».nestedPDeltaC_pos`.
- `trace_nestedPH_sq_sub_nonneg`, `lambdaMax_nestedPH_le_nestedPDeltaBar`,
  `Papers.«arxiv-2609.07281».one_lt_nestedPFactor`, `Papers.«arxiv-2609.07281».nestedPFactor_pos`,
  `nestedPFactor_le_nestedPDeltaC`, `continuousOn_nestedPFactor`,
  `Papers.«arxiv-2609.07281».posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv`,
  `Papers.«arxiv-2609.07281».posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP`,
  `nestedPDeriv_bounds`, `deriv_nestedP_bounds_l2`,
  `Papers.«arxiv-2609.07281».deriv_nestedP_bounds_elementwise`,
  `Papers.«arxiv-2609.07281».exists_fin_two_nestedPDeriv_bounds`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- `\label{defdc}` (lines 328–348): `nestedPDeriv`, `nestedPH`,
  `nestedPDeltaC`, `nestedPDeltaBar`, `nestedPFactor`,
  `Papers.«arxiv-2609.07281».posDef_nestedPDeriv_sub_div`,
  `Papers.«arxiv-2609.07281».posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv`,
  `Papers.«arxiv-2609.07281».posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP`,
  `nestedPDeriv_bounds`, `deriv_nestedP_bounds_l2`,
  `Papers.«arxiv-2609.07281».deriv_nestedP_bounds_elementwise`.
- `\label{dP1}`, `\label{dP2}`, `\label{eqzb8}` (lines 1234–1263):
  `nestedPDeriv_lyapunov`, `posDef_two_card_smul_nestedPDeriv_sub`,
  `posDef_nestedPDeriv_sub_div`, `posDef_nestedPDeriv`.
- `\label{eqdVleV2}`, `\label{eqzb1215}` (lines 1265–1275):
  `hasDerivAt_det_jacobi`, `hasDerivAt_log_det_nestedP`,
  `Papers.«arxiv-2609.07281».trace_nestedPH`,
  `Papers.«arxiv-2609.07281».trace_two_card_smul_nestedPDeriv_mul_inv_eq_log_det`.
- `\label{eqzb1215b}`, `\label{caldc}` (lines 1276–1321):
  `Papers.«arxiv-2609.07281».mul_deriv_log_det_nestedP_of_eval_div`,
  `Papers.«arxiv-2609.07281».exists_polynomial_log_deriv_det_nestedP`,
  `Papers.«arxiv-2609.07281».continuousOn_mul_deriv_log_det_nestedP`,
  `Papers.«arxiv-2609.07281».bddAbove_lambdaMax_nestedPDeriv_mul_inv`,
  `Papers.«arxiv-2609.07281».one_lt_nestedPDeltaC`, `Papers.«arxiv-2609.07281».nestedPDeltaC_pos`.
- Eigenvalue-variance refinement (lines 1325–1344):
  `trace_nestedPH_sq`, `trace_nestedPH_sq_sub_nonneg`,
  `lambdaMax_nestedPH_le_nestedPDeltaBar`, `continuousOn_nestedPFactor`,
  `Papers.«arxiv-2609.07281».one_lt_nestedPFactor`, `Papers.«arxiv-2609.07281».nestedPFactor_pos`.
-/

@[expose] public section

open Filter Polynomial Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Norm-Independent Derivative Wrapper `nestedPDeriv` and Norm-Scope Bridges -/

section NestedPDerivWrapper

private lemma isRationalFunctionOn_deriv {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsRationalFunctionOn f S) (hS : IsOpen S) :
    IsRationalFunctionOn (deriv f) S := by
  obtain ⟨p, q, hq, heq⟩ := isRationalFunctionOn_iff.mp hf
  refine isRationalFunctionOn_iff.mpr
    ⟨p.derivative * q - p * q.derivative, q ^ 2, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · rw [Polynomial.eval_pow]
    exact pow_ne_zero 2 (hq γ hγ)
  · have hrat : HasDerivAt (fun x ↦ p.eval x / q.eval x)
        ((p.derivative.eval γ * q.eval γ - p.eval γ * q.derivative.eval γ) / (q.eval γ) ^ 2) γ :=
      (p.hasDerivAt γ).div (q.hasDerivAt γ) (hq γ hγ)
    have hev : f =ᶠ[𝓝 γ] fun x ↦ p.eval x / q.eval x :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds hγ) heq
    rw [(hrat.congr_of_eventuallyEq hev).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Entrywise parametric derivative $\mathrm{d}P(\gamma)/\mathrm{d}\gamma$ of `nestedP`,
defined coordinatewise via the scalar derivative `deriv` so that its signature is independent of any
norm choice on `Matrix n n ℝ`. -/
noncomputable def nestedPDeriv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  Matrix.of (fun i j ↦ deriv (fun s ↦ nestedP A B s i j) γ)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedPDeriv`. -/
theorem nestedPDeriv_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPDeriv A B γ = Matrix.of (fun i j ↦ deriv (fun s ↦ nestedP A B s i j) γ) := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2609.07281».nestedPDeriv`. -/
@[simp, grind =]
theorem nestedPDeriv_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (i j : n) :
    nestedPDeriv A B γ i j = deriv (fun s ↦ nestedP A B s i j) γ := rfl

/-- `nestedPDeriv A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedPDeriv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    (nestedPDeriv A B γ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, nestedPDeriv_apply, nestedPDeriv_apply]
  have hfun : (fun s ↦ nestedP A B s j i) = fun s ↦ nestedP A B s i j :=
    funext fun s ↦ (isSymm_nestedP A B s).apply i j
  rw [hfun]

section NonemptyNestedPDeriv

variable [Nonempty n]

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedP A B` has derivative
`nestedPDeriv A B γ` at `γ` with respect to the product topology on `Matrix n n ℝ`. -/
theorem hasDerivAt_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    HasDerivAt (nestedP A B) (nestedPDeriv A B γ) γ := by
  have hrat := isRationalMatrixOn_iff.mp (isRationalMatrixOn_nestedP hAB)
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  rw [nestedPDeriv_apply]
  exact ((hrat i j).differentiableAt isOpen_Ioi hγ).hasDerivAt

/-- Under `IsControllableClosedLHP A B`, `nestedPDeriv A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedPDeriv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedPDeriv A B) (Set.Ioi 0) := by
  have hrat := isRationalMatrixOn_iff.mp (isRationalMatrixOn_nestedP hAB)
  exact isRationalMatrixOn_iff.mpr fun i j ↦ isRationalFunctionOn_deriv (hrat i j) isOpen_Ioi

/-- Under `IsControllableClosedLHP A B`, `nestedPDeriv A B` is differentiable at every `γ > 0`. -/
theorem differentiableAt_nestedPDeriv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    DifferentiableAt ℝ (nestedPDeriv A B) γ :=
  (isRationalMatrixOn_nestedPDeriv hAB).differentiableAt isOpen_Ioi hγ

/-- Under `IsControllableClosedLHP A B`, `nestedPDeriv A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedPDeriv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (nestedPDeriv A B) (Set.Ioi 0) :=
  fun _ hγ ↦ (differentiableAt_nestedPDeriv hAB hγ).continuousAt.continuousWithinAt

section ElementwiseBridge

open scoped Matrix.Norms.Elementwise

/-- Under `Matrix.Norms.Elementwise`, `nestedPDeriv A B γ` agrees with `deriv (nestedP A B) γ` for
all `γ > 0` when `IsControllableClosedLHP A B` holds. -/
theorem nestedPDeriv_eq_deriv_elementwise {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    nestedPDeriv A B γ = deriv (nestedP A B) γ :=
  (hasDerivAt_nestedP hAB hγ).deriv.symm

end ElementwiseBridge

section L2Bridge

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, `nestedPDeriv A B γ` agrees with `deriv (nestedP A B) γ` for
all `γ > 0` when `IsControllableClosedLHP A B` holds. -/
theorem nestedPDeriv_eq_deriv_l2 {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    nestedPDeriv A B γ = deriv (nestedP A B) γ :=
  (hasDerivAt_nestedP hAB hγ).deriv.symm

end L2Bridge

end NonemptyNestedPDeriv

end NestedPDerivWrapper

/-! ### 2. Strict Loewner Derivative Lower Bound -/

section LowerLoewnerBound

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

open scoped Matrix.Norms.Elementwise in
/-- Closed-loop sensitivity Lyapunov equation for `nestedPDeriv A B γ`: letting
`A_c = A - B * Bᵀ * nestedP A B γ + (γ / 2) • 1`, we have
`A_cᵀ * nestedPDeriv A B γ + nestedPDeriv A B γ * A_c =
  -nestedX A B γ - nestedY A B γ - (2 * γ) • deriv (nestedX A B) γ`. -/
theorem nestedPDeriv_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ * nestedPDeriv A B γ +
      nestedPDeriv A B γ * (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ)) =
      -nestedX A B γ - nestedY A B γ - (2 * γ) • deriv (nestedX A B) γ := by
  rw [nestedPDeriv_eq_deriv_elementwise hAB hγ]
  exact deriv_nestedP_lyapunov hAB hγ

/-- **Strict scaled Loewner derivative lower bound**: under `IsControllableClosedLHP A B` and
`0 < γ`, `(2 * (Fintype.card n : ℝ) * γ) • nestedPDeriv A B γ - nestedP A B γ` is positive
definite. -/
theorem posDef_two_card_smul_nestedPDeriv_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((2 * (Fintype.card n : ℝ) * γ) • nestedPDeriv A B γ - nestedP A B γ).PosDef := by
  open scoped Matrix.Norms.Elementwise in
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_one : 1 ≤ N := by dsimp only [N]; exact Nat.one_le_cast.mpr Fintype.card_pos
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_one
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  set τ : ℝ := N * γ - 2 * A.trace
  have hτ_pos : 0 < τ := card_mul_sub_two_mul_trace_pos (by linarith)
  set P := nestedP A B γ
  set P' := nestedPDeriv A B γ
  set X := nestedX A B γ
  set Y := nestedY A B γ
  set X' := deriv (nestedX A B) γ
  set Ac := A - B * Bᵀ * P + (γ / 2) • (1 : Matrix n n ℝ)
  set Q₁ := (2 * N * γ) • P - P * B * Bᵀ * P
  set Q₂ := (4 * N * γ ^ 2) • (X' - τ⁻¹ • X)
  set c : ℝ := (4 * N - 2) * γ + 4 * N * γ ^ 2 * τ⁻¹
  have hc_pos : 0 < c := by
    have h4N : 0 < 4 * N - 2 := by linarith
    have hterm1 : 0 < (4 * N - 2) * γ := mul_pos h4N hγ
    have hterm2 : 0 < 4 * N * γ ^ 2 * τ⁻¹ := by positivity
    linarith
  have hQ₁_psd : Q₁.PosSemidef := posSemidef_two_card_smul_nestedP_sub_mul hAB hγ
  have hQ₂_psd : Q₂.PosSemidef :=
    (posSemidef_deriv_nestedX_sub hAB hγ).smul (by positivity)
  have hQ_pd : ((c • X) + (Q₁ + Q₂)).PosDef :=
    ((posDef_nestedX hAB hγ).smul hc_pos).add_posSemidef (hQ₁_psd.add hQ₂_psd)
  have hLyap : Acᵀ * ((2 * N * γ) • P' - P) + ((2 * N * γ) • P' - P) * Ac =
      -((c • X) + (Q₁ + Q₂)) := by
    have hdP' := nestedPDeriv_lyapunov hAB hγ
    have hdP := nestedP_ac_lyapunov hAB hγ
    have hcomb : Acᵀ * ((2 * N * γ) • P' - P) + ((2 * N * γ) • P' - P) * Ac =
        (2 * N * γ) • (Acᵀ * P' + P' * Ac) - (Acᵀ * P + P * Ac) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
      abel
    rw [hcomb, hdP', hdP]
    dsimp only [Q₁, Q₂, c, P, X, Y]
    rw [nestedP_def A B γ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  exact posDef_of_transpose_lyapunov (isHurwitzStable_sub_mul_nestedP_add_half_smul_one hAB hγ)
    hQ_pd hLyap

/-- **Unscaled strict Loewner derivative lower bound**: under `IsControllableClosedLHP A B` and
`0 < γ`, `nestedPDeriv A B γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ` is positive
definite. -/
theorem posDef_nestedPDeriv_sub_div {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPDeriv A B γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef := by
  set s : ℝ := 2 * (Fintype.card n : ℝ) * γ
  have hs_pos : 0 < s := by
    have hN : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hsmul : s⁻¹ • (s • nestedPDeriv A B γ - nestedP A B γ) =
      nestedPDeriv A B γ - s⁻¹ • nestedP A B γ := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  rw [← hsmul]
  exact (posDef_two_card_smul_nestedPDeriv_sub hAB hγ).smul (inv_pos.mpr hs_pos)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedPDeriv A B γ` is positive definite. -/
theorem posDef_nestedPDeriv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPDeriv A B γ).PosDef := by
  set s : ℝ := 2 * (Fintype.card n : ℝ) * γ
  have hs_pos : 0 < s := by
    have hN : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hadd : (nestedPDeriv A B γ - s⁻¹ • nestedP A B γ) + s⁻¹ • nestedP A B γ =
      nestedPDeriv A B γ := sub_add_cancel _ _
  rw [← hadd]
  exact (posDef_nestedPDeriv_sub_div hAB hγ).add
    ((posDef_nestedP hAB hγ).smul (inv_pos.mpr hs_pos))

end LowerLoewnerBound

/-! ### 3. Normalized Symmetric Derivative $H(\gamma)$, Uniform Bound $\delta_{\mathrm{c}}$, and
Pointwise Bound $f(\gamma)$ -/

section NormalizedDerivativeDefs

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Normalized symmetric derivative matrix
$H(\gamma) = 2 n \gamma P(\gamma)^{-1/2} (\mathrm{d}P(\gamma)/\mathrm{d}\gamma) P(\gamma)^{-1/2}$.
-/
noncomputable def nestedPH (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  (2 * (Fintype.card n : ℝ) * γ) •
    ((CFC.sqrt (nestedP A B γ))⁻¹ * nestedPDeriv A B γ * (CFC.sqrt (nestedP A B γ))⁻¹)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedPH`. -/
theorem nestedPH_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPH A B γ =
      (2 * (Fintype.card n : ℝ) * γ) •
        ((CFC.sqrt (nestedP A B γ))⁻¹ * nestedPDeriv A B γ * (CFC.sqrt (nestedP A B γ))⁻¹) := rfl

/-- Uniform derivative bound constant
$\delta_{\mathrm{c}} = \sup_{\gamma > 0} \lambda_{\max}(2 n \gamma (\mathrm{d}P/\mathrm{d}\gamma)
P^{-1})$. -/
noncomputable def nestedPDeltaC (A : Matrix n n ℝ) (B : Matrix n m ℝ) : ℝ :=
  sSup ((fun γ : ℝ ↦
    lambdaMax ((2 * (Fintype.card n : ℝ) * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹))) ''
      Set.Ioi 0)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedPDeltaC`. -/
theorem nestedPDeltaC_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    nestedPDeltaC A B =
      sSup ((fun γ : ℝ ↦
        lambdaMax ((2 * (Fintype.card n : ℝ) * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹))) ''
          Set.Ioi 0) := rfl

/-- Pointwise eigenvalue-variance upper bound
$\overline{\delta}_{\mathrm{c}}(\gamma) = \frac{1}{n}\mathrm{tr}(H(\gamma)) +
\sqrt{\frac{n-1}{n}(\mathrm{tr}(H(\gamma)^2) - \frac{1}{n}(\mathrm{tr}(H(\gamma)))^2)}$. -/
noncomputable def nestedPDeltaBar (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : ℝ :=
  (nestedPH A B γ).trace / (Fintype.card n : ℝ) +
    Real.sqrt ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ)) *
      (((nestedPH A B γ) ^ 2).trace - ((nestedPH A B γ).trace) ^ 2 / (Fintype.card n : ℝ)))

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedPDeltaBar`. -/
theorem nestedPDeltaBar_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPDeltaBar A B γ =
      (nestedPH A B γ).trace / (Fintype.card n : ℝ) +
        Real.sqrt ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ)) *
          (((nestedPH A B γ) ^ 2).trace -
            ((nestedPH A B γ).trace) ^ 2 / (Fintype.card n : ℝ))) := rfl

/-- Refined pointwise derivative bound factor
$f(\gamma) = \min\{\delta_{\mathrm{c}}, \overline{\delta}_{\mathrm{c}}(\gamma)\}$. -/
noncomputable def nestedPFactor (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : ℝ :=
  min (nestedPDeltaC A B) (nestedPDeltaBar A B γ)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedPFactor`. -/
theorem nestedPFactor_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPFactor A B γ = min (nestedPDeltaC A B) (nestedPDeltaBar A B γ) := rfl

/-- `nestedPFactor A B γ ≤ nestedPDeltaC A B` for every `A`, `B`, `γ`. -/
theorem nestedPFactor_le_nestedPDeltaC (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPFactor A B γ ≤ nestedPDeltaC A B :=
  min_le_left _ _

/-- `nestedPFactor A B γ ≤ nestedPDeltaBar A B γ` for every `A`, `B`, `γ`. -/
theorem nestedPFactor_le_nestedPDeltaBar (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedPFactor A B γ ≤ nestedPDeltaBar A B γ :=
  min_le_right _ _

/-- `nestedPH A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedPH (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    (nestedPH A B γ).IsSymm := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  rw [nestedPH_def]
  set S : Matrix n n ℝ := CFC.sqrt (nestedP A B γ)
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (nestedP A B γ))).isHermitian.isSymm
  have hSinv_eq : S⁻¹ᵀ = S⁻¹ := hS_symm.inv.eq
  have hP'_eq : (nestedPDeriv A B γ)ᵀ = nestedPDeriv A B γ := (isSymm_nestedPDeriv A B γ).eq
  rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    hSinv_eq, hP'_eq, Matrix.mul_assoc]

end NormalizedDerivativeDefs

/-! ### 4. Spectral Positivity of `nestedPH`, Jacobi's Formula, and `log det` Trace Identity -/

section SpectralAndJacobi

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma cfcSqrt_posDef_props {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) :
    let S := CFC.sqrt P
    S.IsSymm ∧ S * S = P ∧ IsUnit S.det ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ P⁻¹ = S⁻¹ * S⁻¹ := by
  intro S
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_symm : S.IsSymm := hS_psd.isHermitian.isSymm
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hS_det : S.det ≠ 0 := fun h0 ↦ by
    have hp := hP.det_pos
    rw [← hSS, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hPinv : P⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      P * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by simp only [← hSS, Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv, Matrix.mul_one, hmul_inv]
  exact ⟨hS_symm, hSS, hS_unit, hmul_inv, hinv_mul, hPinv⟩

/-- **Jacobi's determinant derivative formula**: for any matrix curve `M : ℝ → Matrix n n ℝ` with
derivative `dM` at `γ`, `s ↦ (M s).det` has derivative `((M γ).adjugate * dM).trace` at `γ`. -/
theorem hasDerivAt_det_jacobi {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {dM : Matrix n n ℝ} {γ : ℝ} (hM : HasDerivAt M dM γ) :
    HasDerivAt (fun s ↦ (M s).det) ((M γ).adjugate * dM).trace γ := by
  open scoped Matrix.Norms.Operator in
  exact ((Matrix.differentiable_det (M γ)).hasFDerivAt.comp_hasDerivAt γ hM).congr_deriv
    (Matrix.fderiv_det_apply_adjugate (M γ) dM)

section NonemptySpectralAndJacobi

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma nestedPH_sub_one_eq_conj {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    let S := CFC.sqrt (nestedP A B γ)
    Function.Injective (fun v : n → ℝ ↦ v ᵥ* S⁻¹) ∧
      S⁻¹ * ((2 * (Fintype.card n : ℝ) * γ) • nestedPDeriv A B γ - nestedP A B γ) * (S⁻¹)ᴴ =
        nestedPH A B γ - 1 := by
  intro S
  obtain ⟨hS_symm, hSS, _, hmul_inv, hinv_mul, _⟩ := cfcSqrt_posDef_props (posDef_nestedP hAB hγ)
  have hSinv_conj : (S⁻¹)ᴴ = S⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.inv.eq]
  have hSinv_inj : Function.Injective (fun v : n → ℝ ↦ v ᵥ* S⁻¹) := fun x y hxy ↦ by
    dsimp only at hxy
    calc
      x = x ᵥ* (S⁻¹ * S) := by rw [hinv_mul, Matrix.vecMul_one]
      _ = (x ᵥ* S⁻¹) ᵥ* S := by rw [Matrix.vecMul_vecMul]
      _ = (y ᵥ* S⁻¹) ᵥ* S := by rw [hxy]
      _ = y ᵥ* (S⁻¹ * S) := by rw [← Matrix.vecMul_vecMul]
      _ = y := by rw [hinv_mul, Matrix.vecMul_one]
  refine ⟨hSinv_inj, ?_⟩
  rw [hSinv_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hSS]
  have h1 : S⁻¹ * (S * S) * S⁻¹ = 1 := by
    calc
      S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, Matrix.mul_one]
  rw [h1, ← nestedPH_def]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma sqrt_mul_smul_one_sub_nestedPH_mul_conjTranspose {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) (r : ℝ) :
    let S := CFC.sqrt (nestedP A B γ)
    S * (r • (1 : Matrix n n ℝ) - nestedPH A B γ) * Sᴴ =
      r • nestedP A B γ - (2 * (Fintype.card n : ℝ) * γ) • nestedPDeriv A B γ := by
  intro S
  obtain ⟨hS_symm, hSS, _, hmul_inv, hinv_mul, _⟩ := cfcSqrt_posDef_props (posDef_nestedP hAB hγ)
  have hS_conj : Sᴴ = S := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq]
  rw [hS_conj, nestedPH_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hSS, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  calc
    S * (S⁻¹ * nestedPDeriv A B γ * S⁻¹) * S = (S * S⁻¹) * nestedPDeriv A B γ * (S⁻¹ * S) := by
      simp only [Matrix.mul_assoc]
    _ = nestedPDeriv A B γ := by rw [hmul_inv, hinv_mul, Matrix.one_mul, Matrix.mul_one]

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedPH A B γ - 1` is positive definite
($H(\gamma) > I_n$). -/
theorem posDef_nestedPH_sub_one {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPH A B γ - 1).PosDef := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨hinj, heq⟩ := nestedPH_sub_one_eq_conj hAB hγ
  rw [← heq]
  exact (posDef_two_card_smul_nestedPDeriv_sub hAB hγ).mul_mul_conjTranspose_same hinj

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedPH A B γ` is positive definite. -/
theorem posDef_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPH A B γ).PosDef := by
  have hadd : (nestedPH A B γ - 1) + 1 = nestedPH A B γ := sub_add_cancel _ _
  rw [← hadd]
  exact (posDef_nestedPH_sub_one hAB hγ).add Matrix.PosDef.one

/-- Similarity invariance of `lambdaMax` between `nestedPH A B γ` and
`(2 * Fintype.card n * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)`. -/
theorem lambdaMax_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    lambdaMax (nestedPH A B γ) =
      lambdaMax ((2 * (Fintype.card n : ℝ) * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)) := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨_, _, hS_unit, _, hinv_mul, hPinv⟩ := cfcSqrt_posDef_props (posDef_nestedP hAB hγ)
  set S : Matrix n n ℝ := CFC.sqrt (nestedP A B γ)
  have hconj : S⁻¹ * ((2 * (Fintype.card n : ℝ) * γ) •
      (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)) * S = nestedPH A B γ := by
    rw [nestedPH_def, hPinv, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      S⁻¹ * (nestedPDeriv A B γ * (S⁻¹ * S⁻¹)) * S =
          S⁻¹ * nestedPDeriv A B γ * S⁻¹ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * nestedPDeriv A B γ * S⁻¹ := by rw [hinv_mul, Matrix.mul_one]
  rw [← hconj, lambdaMax_conj_of_isUnit hS_unit]

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `1 < lambdaMax (nestedPH A B γ)`. -/
theorem one_lt_lambdaMax_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    1 < lambdaMax (nestedPH A B γ) := by
  classical
  let i₀ : n := Classical.arbitrary n
  let x : EuclideanSpace ℝ n := PiLp.single 2 i₀ (1 : ℝ)
  have hx_norm : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have h1 : x.ofLp i₀ = 0 := congrFun h0 i₀
    simp [x] at h1
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have hsq : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [← hsq, hx_norm, one_pow]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (posDef_nestedPH_sub_one hAB hγ)).2 hx_ne
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_dot, sub_pos] at hpos
  have hle := quadForm_le_lambdaMax_mul_norm_sq (isSymm_nestedPH A B γ) x
  rw [hx_norm, one_pow, mul_one] at hle
  exact hpos.trans_le hle

/-- Under `IsControllableClosedLHP A B` and `0 < γ`,
`lambdaMax (nestedPH A B γ) ≤ (nestedPH A B γ).trace`. -/
theorem lambdaMax_nestedPH_le_trace {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    lambdaMax (nestedPH A B γ) ≤ (nestedPH A B γ).trace := by
  have hpd := posDef_nestedPH hAB hγ
  have hH := hpd.isHermitian
  have hmem := (isGreatest_lambdaMax_of_isSymm (isSymm_nestedPH A B γ)).1
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have htr : (nestedPH A B γ).trace = ∑ j : n, hH.eigenvalues j := by
    simpa using hH.trace_eq_sum_eigenvalues
  rw [← hi, htr]
  exact Finset.single_le_sum (fun j _ ↦ hpd.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Trace congruence `(nestedPH A B γ).trace =
((2 * Fintype.card n * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)).trace`. -/
theorem trace_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPH A B γ).trace =
      ((2 * (Fintype.card n : ℝ) * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)).trace := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨_, _, _, _, _, hPinv⟩ := cfcSqrt_posDef_props (posDef_nestedP hAB hγ)
  set S : Matrix n n ℝ := CFC.sqrt (nestedP A B γ)
  rw [nestedPH_def, hPinv, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_cycle S⁻¹ (nestedPDeriv A B γ) S⁻¹]
  exact Matrix.trace_mul_comm (S⁻¹ * S⁻¹) (nestedPDeriv A B γ)

/-- Squared-trace congruence `((nestedPH A B γ) ^ 2).trace =
(((2 * Fintype.card n * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)) ^ 2).trace`. -/
theorem trace_nestedPH_sq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPH A B γ) ^ 2).trace =
      (((2 * (Fintype.card n : ℝ) * γ) •
        (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)) ^ 2).trace := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨_, _, _, _, _, hPinv⟩ := cfcSqrt_posDef_props (posDef_nestedP hAB hγ)
  set S : Matrix n n ℝ := CFC.sqrt (nestedP A B γ)
  set P' := nestedPDeriv A B γ
  set c : ℝ := 2 * (Fintype.card n : ℝ) * γ
  rw [nestedPH_def, sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, hPinv]
  congr 1
  have h1 : (S⁻¹ * P' * S⁻¹) * (S⁻¹ * P' * S⁻¹) = S⁻¹ * (P' * (S⁻¹ * S⁻¹) * P') * S⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle S⁻¹ (P' * (S⁻¹ * S⁻¹) * P') S⁻¹]
  calc
    (S⁻¹ * S⁻¹ * (P' * (S⁻¹ * S⁻¹) * P')).trace =
        ((P' * (S⁻¹ * S⁻¹) * P') * (S⁻¹ * S⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = (P' * (S⁻¹ * S⁻¹) * (P' * (S⁻¹ * S⁻¹))).trace := by simp only [Matrix.mul_assoc]

/-- Logarithmic-determinant derivative of `nestedP A B`: for `0 < γ`,
`s ↦ Real.log (nestedP A B s).det` has derivative
`(nestedPDeriv A B γ * (nestedP A B γ)⁻¹).trace` at `γ`. -/
theorem hasDerivAt_log_det_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    HasDerivAt (fun s ↦ Real.log (nestedP A B s).det)
      ((nestedPDeriv A B γ * (nestedP A B γ)⁻¹).trace) γ := by
  open scoped Matrix.Norms.Operator in
  have hpd := posDef_nestedP hAB hγ
  have hcomp := (Matrix.hasFDerivAt_log_det_of_posDef hpd).comp_hasDerivAt γ
    (hasDerivAt_nestedP hAB hγ)
  refine hcomp.congr_deriv ?_
  have hfderiv := Matrix.fderiv_log_det_apply_of_posDef hpd (nestedPDeriv A B γ)
  have hL := (DFunLike.congr_fun (Matrix.hasFDerivAt_log_det_of_posDef hpd).fderiv
    (nestedPDeriv A B γ)).symm.trans hfderiv
  exact hL.trans (Matrix.trace_mul_comm (nestedP A B γ)⁻¹ (nestedPDeriv A B γ))

/-- Adjugate-Jacobi identity `(nestedPDeriv A B γ * (nestedP A B γ)⁻¹).trace =
((nestedP A B γ).det)⁻¹ * deriv (fun s ↦ (nestedP A B s).det) γ`. -/
theorem trace_nestedPDeriv_mul_inv_eq_inv_det_mul_deriv_det {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPDeriv A B γ * (nestedP A B γ)⁻¹).trace =
      ((nestedP A B γ).det)⁻¹ * deriv (fun s ↦ (nestedP A B s).det) γ := by
  rw [(hasDerivAt_det_jacobi (hasDerivAt_nestedP hAB hγ)).deriv, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (nestedPDeriv A B γ) (nestedP A B γ).adjugate]

/-- **Scaled trace `log det` identity**: for `0 < γ`,
`((2 * Fintype.card n * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)).trace =
  2 * Fintype.card n * γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ`. -/
theorem trace_two_card_smul_nestedPDeriv_mul_inv_eq_log_det {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((2 * (Fintype.card n : ℝ) * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)).trace =
      2 * (Fintype.card n : ℝ) * γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ := by
  rw [Matrix.trace_smul, smul_eq_mul, (hasDerivAt_log_det_nestedP hAB hγ).deriv]

end NonemptySpectralAndJacobi

end SpectralAndJacobi

/-! ### 5. Rational Logarithmic-Derivative Asymptotics and Finiteness of `nestedPDeltaC` -/

section RationalLogDerivFiniteness

private lemma exists_eq_pow_X_mul_eval_zero_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ (a : ℕ) (p₁ : Polynomial ℝ), p = Polynomial.X ^ a * p₁ ∧ p₁.eval 0 ≠ 0 := by
  suffices h : ∀ d : ℕ, ∀ q : Polynomial ℝ, q.natDegree = d → q ≠ 0 →
      ∃ (a : ℕ) (q₁ : Polynomial ℝ), q = Polynomial.X ^ a * q₁ ∧ q₁.eval 0 ≠ 0 from
    h p.natDegree p rfl hp
  intro d
  refine Nat.strongRecOn d fun d ih q hdeg hq ↦ ?_
  by_cases h0 : q.eval 0 = 0
  · have hdvd : Polynomial.X ∣ q := by
      simpa using Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨r, rfl⟩ := hdvd
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul hq
    have hlt : r.natDegree < d := by
      rw [← hdeg, Polynomial.natDegree_mul Polynomial.X_ne_zero hr_ne, Polynomial.natDegree_X]
      omega
    obtain ⟨a, q₁, hr_eq, hq₁0⟩ := ih r.natDegree hlt r rfl hr_ne
    exact ⟨a + 1, q₁, by rw [hr_eq, ← mul_assoc, ← pow_succ'], hq₁0⟩
  · exact ⟨0, q, by simp, h0⟩

private lemma mul_eval_derivative_eq_sum (r : Polynomial ℝ) (γ : ℝ) :
    γ * r.derivative.eval γ =
      ∑ i ∈ Finset.range (r.natDegree + 1), ((i : ℝ) * r.coeff i) * γ ^ i := by
  conv_lhs => rw [r.as_sum_range_C_mul_X_pow]
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  cases i with
  | zero => simp
  | succ k =>
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_div_pow_atTop (d : ℕ) (c : ℕ → ℝ) :
    Tendsto (fun γ : ℝ ↦ (∑ i ∈ Finset.range (d + 1), c i * γ ^ i) / γ ^ d)
      atTop (𝓝 (c d)) := by
  have hev : (fun γ : ℝ ↦ (∑ i ∈ Finset.range (d + 1), c i * γ ^ i) / γ ^ d) =ᶠ[atTop]
      fun γ : ℝ ↦ ∑ i ∈ Finset.range (d + 1), c i * (γ⁻¹) ^ (d - i) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : γ ^ d = γ ^ (d - i) * γ ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hpow, mul_div_mul_right (c i) (γ ^ (d - i)) (pow_ne_zero i hγ.ne'),
      div_eq_mul_inv, inv_pow]
  refine Tendsto.congr' hev.symm ?_
  have hsum : Tendsto (fun γ : ℝ ↦ ∑ i ∈ Finset.range (d + 1), c i * (γ⁻¹) ^ (d - i)) atTop
      (𝓝 (∑ i ∈ Finset.range (d + 1), if i = d then c d else 0)) := by
    refine tendsto_finset_sum_real _ fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hid : i = d
    · subst hid; simp
    · have hsub_ne : d - i ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hi_le hid)
      simpa only [hid, ↓reduceIte, zero_pow hsub_ne, mul_zero] using
        (tendsto_inv_atTop_zero.pow (d - i)).const_mul (c i)
  have hite : (∑ i ∈ Finset.range (d + 1), if i = d then c d else 0) = c d := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  rwa [hite] at hsum

private lemma tendsto_mul_derivative_div_atTop {r : Polynomial ℝ} (hr : r ≠ 0) :
    Tendsto (fun γ : ℝ ↦ γ * r.derivative.eval γ / r.eval γ)
      atTop (𝓝 (r.natDegree : ℝ)) := by
  set d := r.natDegree
  have hlead : r.coeff d ≠ 0 := by
    change r.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hr
  have hnum : Tendsto
      (fun γ : ℝ ↦ (∑ i ∈ Finset.range (d + 1), ((i : ℝ) * r.coeff i) * γ ^ i) / γ ^ d)
      atTop (𝓝 ((d : ℝ) * r.coeff d)) :=
    tendsto_sum_div_pow_atTop d (fun i ↦ (i : ℝ) * r.coeff i)
  have hden : Tendsto
      (fun γ : ℝ ↦ (∑ i ∈ Finset.range (d + 1), r.coeff i * γ ^ i) / γ ^ d)
      atTop (𝓝 (r.coeff d)) :=
    tendsto_sum_div_pow_atTop d (fun i ↦ r.coeff i)
  have hquot := Filter.Tendsto.div hnum hden hlead
  rw [mul_div_cancel_right₀ (d : ℝ) hlead] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  dsimp only [Pi.div_apply, d]
  rw [← mul_eval_derivative_eq_sum r γ, ← Polynomial.eval_eq_sum_range,
    div_div_div_cancel_right₀ (pow_ne_zero r.natDegree hγ.ne')]

private lemma bddAbove_Ioi_of_continuousOn_of_tendsto {g : ℝ → ℝ} {L₀ L₁ : ℝ}
    (hcont : ContinuousOn g (Set.Ioi 0))
    (h0 : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L₀))
    (hinf : Tendsto g atTop (𝓝 L₁)) :
    BddAbove (g '' Set.Ioi 0) := by
  have hev0 : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0), g γ < L₀ + 1 :=
    h0.eventually (gt_mem_nhds (lt_add_one L₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev0
  have hev_inf : ∀ᶠ γ in atTop, g γ < L₁ + 1 :=
    hinf.eventually (gt_mem_nhds (lt_add_one L₁))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev_inf
  set a : ℝ := δ / 2
  have ha_pos : 0 < a := half_pos hδ_pos
  set b : ℝ := max a (max R 1)
  have hab : a ≤ b := le_max_left _ _
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun γ hγ ↦ ha_pos.trans_le hγ.1
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hcont.mono hsub)).bddAbove
  refine ⟨max C (max (L₀ + 1) (L₁ + 1)), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ_pos : 0 < γ := hγ
  rcases lt_or_ge γ a with hlt | hge
  · have hmem : γ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
      refine ⟨?_, hγ_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ_pos]
      exact hlt.trans (half_lt_self hδ_pos)
    exact (hδ hmem).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt γ b with hle | hgt
    · exact (hC ⟨γ, ⟨hge, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have hR_le : R ≤ γ :=
        ((le_max_left R 1).trans (le_max_right a _)).trans hgt.le
      exact (hR γ hR_le).le.trans ((le_max_right _ _).trans (le_max_right _ _))

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **Logarithmic-derivative formula and endpoint limits for any factored rational representation**
of `(nestedP A B γ).det`: if `(nestedP A B γ).det = p.eval γ / q.eval γ` on `(0, ∞)` with
`p = X ^ a * p₁`, `q = X ^ b * q₁`, `p₁.eval 0 ≠ 0`, and `q₁.eval 0 ≠ 0`, then
`γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ` equals
`(a : ℝ) - (b : ℝ) + γ * p₁.derivative.eval γ / p₁.eval γ - γ * q₁.derivative.eval γ / q₁.eval γ`
for all `γ > 0`, converges to `(a : ℝ) - (b : ℝ)` as `γ ↓ 0`, and converges to
`(p.natDegree : ℝ) - (q.natDegree : ℝ)` as `γ → ∞`. -/
theorem mul_deriv_log_det_nestedP_of_eval_div {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B)
    {p q p₁ q₁ : Polynomial ℝ} {a b : ℕ}
    (hq_ne : ∀ γ ∈ Set.Ioi (0 : ℝ), q.eval γ ≠ 0)
    (hdet : ∀ γ ∈ Set.Ioi (0 : ℝ), (nestedP A B γ).det = p.eval γ / q.eval γ)
    (hp_fac : p = Polynomial.X ^ a * p₁) (hq_fac : q = Polynomial.X ^ b * q₁)
    (hp₁0 : p₁.eval 0 ≠ 0) (hq₁0 : q₁.eval 0 ≠ 0) :
    (∀ γ ∈ Set.Ioi (0 : ℝ), p₁.eval γ ≠ 0 ∧ q₁.eval γ ≠ 0) ∧
      (∀ γ ∈ Set.Ioi (0 : ℝ),
        γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ =
          (a : ℝ) - (b : ℝ) + γ * p₁.derivative.eval γ / p₁.eval γ -
            γ * q₁.derivative.eval γ / q₁.eval γ) ∧
      Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((a : ℝ) - (b : ℝ))) ∧
      Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
        atTop (𝓝 ((p.natDegree : ℝ) - (q.natDegree : ℝ))) := by
  have hp₁_ne_zero : p₁ ≠ 0 := fun h ↦ hp₁0 (by simp [h])
  have hq₁_ne_zero : q₁ ≠ 0 := fun h ↦ hq₁0 (by simp [h])
  have hpq₁_pos_ne : ∀ γ ∈ Set.Ioi (0 : ℝ), p₁.eval γ ≠ 0 ∧ q₁.eval γ ≠ 0 := by
    intro γ hγ
    have hγ_pos : 0 < γ := hγ
    have hp_ne : p.eval γ ≠ 0 := fun h0 ↦ by
      have hpos := (posDef_nestedP hAB hγ_pos).det_pos
      rw [hdet γ hγ, h0, zero_div] at hpos
      exact lt_irrefl 0 hpos
    rw [hp_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp_ne
    have hq_ne' := hq_ne γ hγ
    rw [hq_fac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hq_ne'
    exact ⟨right_ne_zero_of_mul hp_ne, right_ne_zero_of_mul hq_ne'⟩
  have hformula : ∀ γ ∈ Set.Ioi (0 : ℝ),
      γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ =
        (a : ℝ) - (b : ℝ) + γ * p₁.derivative.eval γ / p₁.eval γ -
          γ * q₁.derivative.eval γ / q₁.eval γ := by
    intro γ hγ
    have hγ_pos : 0 < γ := hγ
    obtain ⟨hp₁_γ, hq₁_γ⟩ := hpq₁_pos_ne γ hγ
    have hev : (fun s ↦ Real.log (nestedP A B s).det) =ᶠ[𝓝 γ]
        fun s ↦ ((a : ℝ) * Real.log s + Real.log (p₁.eval s)) -
          ((b : ℝ) * Real.log s + Real.log (q₁.eval s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hγ_pos] with s hs
      have hs_pos : 0 < s := hs
      obtain ⟨hp₁_s, hq₁_s⟩ := hpq₁_pos_ne s hs
      have hpow_a : s ^ a ≠ 0 := pow_ne_zero a hs_pos.ne'
      have hpow_b : s ^ b ≠ 0 := pow_ne_zero b hs_pos.ne'
      rw [hdet s hs, hp_fac, hq_fac, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
        Real.log_div (mul_ne_zero hpow_a hp₁_s) (mul_ne_zero hpow_b hq₁_s),
        Real.log_mul hpow_a hp₁_s, Real.log_mul hpow_b hq₁_s, Real.log_pow, Real.log_pow]
    have hd_rhs : HasDerivAt
        (fun s ↦ ((a : ℝ) * Real.log s + Real.log (p₁.eval s)) -
          ((b : ℝ) * Real.log s + Real.log (q₁.eval s)))
        (((a : ℝ) * γ⁻¹ + p₁.derivative.eval γ / p₁.eval γ) -
          ((b : ℝ) * γ⁻¹ + q₁.derivative.eval γ / q₁.eval γ)) γ :=
      (((Real.hasDerivAt_log hγ_pos.ne').const_mul (a : ℝ)).add
        ((p₁.hasDerivAt γ).log hp₁_γ)).sub
        (((Real.hasDerivAt_log hγ_pos.ne').const_mul (b : ℝ)).add
          ((q₁.hasDerivAt γ).log hq₁_γ))
    rw [(hd_rhs.congr_of_eventuallyEq hev).deriv]
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    field_simp [hγ_ne, hp₁_γ, hq₁_γ]
    ring
  let rhs : ℝ → ℝ := fun γ ↦
    (a : ℝ) - (b : ℝ) + γ * p₁.derivative.eval γ / p₁.eval γ -
      γ * q₁.derivative.eval γ / q₁.eval γ
  have htend0 : Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((a : ℝ) - (b : ℝ))) := by
    have hcont0 : ContinuousAt rhs 0 := by
      dsimp only [rhs]
      refine ((continuousAt_const.add ?_).sub ?_)
      · exact (continuousAt_id.mul p₁.derivative.continuous.continuousAt).div
          p₁.continuous.continuousAt hp₁0
      · exact (continuousAt_id.mul q₁.derivative.continuous.continuousAt).div
          q₁.continuous.continuousAt hq₁0
    have hrhs0 : rhs 0 = (a : ℝ) - (b : ℝ) := by simp [rhs]
    have hlim : Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((a : ℝ) - (b : ℝ))) := by
      rw [← hrhs0]
      exact hcont0.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ (hformula γ hγ).symm)
  have htend_inf : Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
      atTop (𝓝 ((p.natDegree : ℝ) - (q.natDegree : ℝ))) := by
    have hp_deg : p.natDegree = a + p₁.natDegree := by
      rw [hp_fac, Polynomial.natDegree_mul (pow_ne_zero a Polynomial.X_ne_zero) hp₁_ne_zero,
        Polynomial.natDegree_X_pow]
    have hq_deg : q.natDegree = b + q₁.natDegree := by
      rw [hq_fac, Polynomial.natDegree_mul (pow_ne_zero b Polynomial.X_ne_zero) hq₁_ne_zero,
        Polynomial.natDegree_X_pow]
    have hlim_rhs : Tendsto rhs atTop
        (𝓝 ((a : ℝ) - (b : ℝ) + (p₁.natDegree : ℝ) - (q₁.natDegree : ℝ))) :=
      ((tendsto_const_nhds.add (tendsto_mul_derivative_div_atTop hp₁_ne_zero)).sub
        (tendsto_mul_derivative_div_atTop hq₁_ne_zero))
    have hdeg_eq : (a : ℝ) - (b : ℝ) + (p₁.natDegree : ℝ) - (q₁.natDegree : ℝ) =
        (p.natDegree : ℝ) - (q.natDegree : ℝ) := by
      rw [hp_deg, hq_deg, Nat.cast_add, Nat.cast_add]; ring
    rw [hdeg_eq] at hlim_rhs
    exact hlim_rhs.congr'
      (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun γ hγ ↦ (hformula γ hγ).symm)
  exact ⟨hpq₁_pos_ne, hformula, htend0, htend_inf⟩

/-- **Existence of a factored rational determinant representation and logarithmic-derivative
asymptotics** for `nestedP A B` on `Set.Ioi 0`. -/
theorem exists_polynomial_log_deriv_det_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ∃ (p q p₁ q₁ : Polynomial ℝ) (a b : ℕ),
      p = Polynomial.X ^ a * p₁ ∧
        q = Polynomial.X ^ b * q₁ ∧
        p₁.eval 0 ≠ 0 ∧
        q₁.eval 0 ≠ 0 ∧
        (∀ γ ∈ Set.Ioi (0 : ℝ),
          p.eval γ ≠ 0 ∧ q.eval γ ≠ 0 ∧ p₁.eval γ ≠ 0 ∧ q₁.eval γ ≠ 0 ∧
            (nestedP A B γ).det = p.eval γ / q.eval γ) ∧
        (∀ γ ∈ Set.Ioi (0 : ℝ),
          γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ =
            (a : ℝ) - (b : ℝ) + γ * p₁.derivative.eval γ / p₁.eval γ -
              γ * q₁.derivative.eval γ / q₁.eval γ) ∧
        Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((a : ℝ) - (b : ℝ))) ∧
        Tendsto (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
          atTop (𝓝 ((p.natDegree : ℝ) - (q.natDegree : ℝ))) := by
  obtain ⟨p, q, hq_ne, hdet⟩ :=
    isRationalFunctionOn_iff.mp (isRationalMatrixOn_nestedP hAB).det
  have hp_pos_ne : ∀ γ ∈ Set.Ioi (0 : ℝ), p.eval γ ≠ 0 := fun γ hγ ↦ by
    intro h0
    have hpos := (posDef_nestedP hAB hγ).det_pos
    rw [hdet γ hγ, h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hp_ne : p ≠ 0 := fun h ↦ hp_pos_ne 1 zero_lt_one (by simp [h])
  have hq_ne_zero : q ≠ 0 := fun h ↦ hq_ne 1 zero_lt_one (by simp [h])
  obtain ⟨a, p₁, hp_fac, hp₁0⟩ := exists_eq_pow_X_mul_eval_zero_ne_zero hp_ne
  obtain ⟨b, q₁, hq_fac, hq₁0⟩ := exists_eq_pow_X_mul_eval_zero_ne_zero hq_ne_zero
  obtain ⟨hpq₁, hform, ht0, htinf⟩ :=
    mul_deriv_log_det_nestedP_of_eval_div hAB hq_ne hdet hp_fac hq_fac hp₁0 hq₁0
  refine ⟨p, q, p₁, q₁, a, b, hp_fac, hq_fac, hp₁0, hq₁0, ?_, hform, ht0, htinf⟩
  intro γ hγ
  exact ⟨hp_pos_ne γ hγ, hq_ne γ hγ, (hpq₁ γ hγ).1, (hpq₁ γ hγ).2, hdet γ hγ⟩

/-- Under `IsControllableClosedLHP A B`, `γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ`
is a rational scalar function on `Set.Ioi 0`. -/
theorem isRationalFunctionOn_mul_deriv_log_det_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalFunctionOn (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ)
      (Set.Ioi 0) := by
  let S : Set ℝ := Set.Ioi 0
  have hdet : ∀ γ ∈ S, (nestedP A B γ).det ≠ 0 := fun _ hγ ↦ (posDef_nestedP hAB hγ).det_pos.ne'
  have hM : IsRationalMatrixOn (fun γ ↦ nestedPDeriv A B γ * (nestedP A B γ)⁻¹) S :=
    (isRationalMatrixOn_nestedPDeriv hAB).mul ((isRationalMatrixOn_nestedP hAB).inv hdet)
  have htr : IsRationalFunctionOn (fun γ ↦ (nestedPDeriv A B γ * (nestedP A B γ)⁻¹).trace) S :=
    isRationalFunctionOn_finset_sum Finset.univ fun i _ ↦ (isRationalMatrixOn_iff.mp hM) i i
  exact ((isRationalFunctionOn_id S).mul htr).congr fun γ hγ ↦ by
    rw [(hasDerivAt_log_det_nestedP hAB hγ).deriv]

/-- Under `IsControllableClosedLHP A B`, `γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ`
is continuous on `Set.Ioi 0`. -/
theorem continuousOn_mul_deriv_log_det_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ) (Set.Ioi 0) :=
  fun _ hγ ↦
    ((isRationalFunctionOn_mul_deriv_log_det_nestedP hAB).differentiableAt
      isOpen_Ioi hγ).continuousAt.continuousWithinAt

/-- Under `IsControllableClosedLHP A B`, `γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ`
is bounded above on `Set.Ioi 0`. -/
theorem bddAbove_mul_deriv_log_det_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    BddAbove ((fun γ ↦ γ * deriv (fun s ↦ Real.log (nestedP A B s).det) γ) '' Set.Ioi 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht0, htinf⟩ :=
    exists_polynomial_log_deriv_det_nestedP hAB
  exact bddAbove_Ioi_of_continuousOn_of_tendsto
    (continuousOn_mul_deriv_log_det_nestedP hAB) ht0 htinf

/-- Under `IsControllableClosedLHP A B`, `γ ↦ (nestedPH A B γ).trace` is bounded above on
`Set.Ioi 0`. -/
theorem bddAbove_trace_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    BddAbove ((fun γ ↦ (nestedPH A B γ).trace) '' Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := bddAbove_mul_deriv_log_det_nestedP hAB
  have hN_nn : 0 ≤ 2 * (Fintype.card n : ℝ) := by positivity
  refine ⟨2 * (Fintype.card n : ℝ) * C, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only
  rw [trace_nestedPH hAB hγ, trace_two_card_smul_nestedPDeriv_mul_inv_eq_log_det hAB hγ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC ⟨γ, hγ, rfl⟩) hN_nn

/-- **Finiteness (`BddAbove`) of the spectral supremum defining `nestedPDeltaC A B`**. -/
theorem bddAbove_lambdaMax_nestedPDeriv_mul_inv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    BddAbove ((fun γ : ℝ ↦
      lambdaMax ((2 * (Fintype.card n : ℝ) * γ) •
        (nestedPDeriv A B γ * (nestedP A B γ)⁻¹))) '' Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := bddAbove_trace_nestedPH hAB
  refine ⟨C, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  dsimp only
  rw [← lambdaMax_nestedPH hAB hγ]
  exact (lambdaMax_nestedPH_le_trace hAB hγ).trans (hC ⟨γ, hγ, rfl⟩)

/-- Pointwise upper bound `lambdaMax (nestedPH A B γ) ≤ nestedPDeltaC A B` for all `γ > 0`. -/
theorem lambdaMax_nestedPH_le_nestedPDeltaC {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    lambdaMax (nestedPH A B γ) ≤ nestedPDeltaC A B := by
  rw [lambdaMax_nestedPH hAB hγ, nestedPDeltaC_def]
  exact le_csSup (bddAbove_lambdaMax_nestedPDeriv_mul_inv hAB) ⟨γ, hγ, rfl⟩

/-- Under `IsControllableClosedLHP A B`, `1 < nestedPDeltaC A B`. -/
theorem one_lt_nestedPDeltaC {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    1 < nestedPDeltaC A B :=
  (one_lt_lambdaMax_nestedPH hAB zero_lt_one).trans_le
    (lambdaMax_nestedPH_le_nestedPDeltaC hAB zero_lt_one)

/-- Under `IsControllableClosedLHP A B`, `0 < nestedPDeltaC A B`. -/
theorem nestedPDeltaC_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    0 < nestedPDeltaC A B :=
  zero_lt_one.trans (one_lt_nestedPDeltaC hAB)

end RationalLogDerivFiniteness

/-! ### 6. Eigenvalue-Variance Bound, Continuity of `nestedPFactor`, and Complete Loewner Chain -/

section EigenvalueVarianceAndLoewnerChain

private lemma trace_sq_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    (H ^ 2).trace = ∑ i : n, ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i) ^ 2 := by
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  let U : Matrix n n ℝ := hHerm.eigenvectorUnitary
  let D : Matrix n n ℝ := Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)
  have hspec : H = U * D * star U := hHerm.spectral_theorem
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hH2 : H ^ 2 = U * (D * D) * star U := by
    rw [sq, hspec]
    calc
      (U * D * star U) * (U * D * star U) = U * D * (star U * U) * D * star U := by
        simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hH2, Matrix.trace_mul_cycle U (D * D) (star U), hstarU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, sq]

private lemma sum_sq_sub_mean_eq_trace_sq_sub {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) :
    let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
    let N : ℝ := (Fintype.card n : ℝ)
    ∑ i : n, (hHerm.eigenvalues i - H.trace / N) ^ 2 =
      (H ^ 2).trace - (H.trace) ^ 2 / N := by
  intro hHerm N
  have hN_ne : N ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have htr : H.trace = ∑ i : n, hHerm.eigenvalues i := by
    simpa using hHerm.trace_eq_sum_eigenvalues
  have htr2 : (H ^ 2).trace = ∑ i : n, (hHerm.eigenvalues i) ^ 2 :=
    trace_sq_eq_sum_sq_eigenvalues hH
  have hexp : ∑ i : n, (hHerm.eigenvalues i - H.trace / N) ^ 2 =
      (∑ i : n, (hHerm.eigenvalues i) ^ 2) -
        2 * (H.trace / N) * (∑ i : n, hHerm.eigenvalues i) +
        N * (H.trace / N) ^ 2 := by
    have hterm : ∀ i : n, (hHerm.eigenvalues i - H.trace / N) ^ 2 =
        ((hHerm.eigenvalues i) ^ 2 - 2 * (H.trace / N) * hHerm.eigenvalues i) +
          (H.trace / N) ^ 2 := fun i ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hexp, ← htr2, ← htr]
  field_simp [hN_ne]
  ring

private lemma lambdaMax_le_mean_add_sqrt_variance {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsSymm) :
    lambdaMax H ≤ H.trace / (Fintype.card n : ℝ) +
      Real.sqrt ((((Fintype.card n : ℝ) - 1) / (Fintype.card n : ℝ)) *
        ((H ^ 2).trace - (H.trace) ^ 2 / (Fintype.card n : ℝ))) := by
  let hHerm := Matrix.isHermitian_iff_isSymm.mpr hH
  set N : ℝ := (Fintype.card n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmem := (isGreatest_lambdaMax_of_isSymm hH).1
  rw [hHerm.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨k, hk⟩ := hmem
  have htr : H.trace = ∑ i : n, hHerm.eigenvalues i := by
    simpa using hHerm.trace_eq_sum_eigenvalues
  by_cases hcard1 : Fintype.card n = 1
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have huniv : (Finset.univ : Finset n) = {k} := by
      ext i; simp [Subsingleton.elim i k]
    have hN1 : N = 1 := by dsimp only [N]; exact_mod_cast hcard1
    rw [← hk, htr, huniv, Finset.sum_singleton, hN1]
    simp
  · have hcard2 : 2 ≤ Fintype.card n := by
      have := Fintype.card_pos (α := n); omega
    have hN1_pos : 0 < N - 1 := by
      have : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hcard2
      linarith
    set μ : ℝ := H.trace / N
    let d : n → ℝ := fun i ↦ hHerm.eigenvalues i - μ
    let S : Finset n := Finset.univ.erase k
    have hS_card : (S.card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have hsum_d : ∑ i : n, d i = 0 := by
      simp only [d, Finset.sum_sub_distrib, ← htr, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      dsimp only [μ, N]
      rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
    have hsum_S : ∑ i ∈ S, d i = -d k := by
      have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)
      linarith
    set m : ℝ := -d k / (N - 1)
    have hvar_S : 0 ≤ (∑ i ∈ S, (d i) ^ 2) - (d k) ^ 2 / (N - 1) := by
      have hnn : 0 ≤ ∑ i ∈ S, (d i - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ S, (d i - m) ^ 2 =
          (∑ i ∈ S, (d i) ^ 2) - 2 * m * (∑ i ∈ S, d i) + (S.card : ℝ) * m ^ 2 := by
        have hterm : ∀ i : n, (d i - m) ^ 2 = ((d i) ^ 2 - 2 * m * d i) + m ^ 2 := fun _ ↦ by ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
      rw [hexp, hsum_S, hS_card] at hnn
      dsimp only [m] at hnn
      have hsimp : (∑ i ∈ S, d i ^ 2) - 2 * (-d k / (N - 1)) * -d k +
          (N - 1) * (-d k / (N - 1)) ^ 2 =
          (∑ i ∈ S, d i ^ 2) - (d k) ^ 2 / (N - 1) := by
        field_simp [hN1_pos.ne']
        ring
      rwa [hsimp] at hnn
    have htot : (N / (N - 1)) * (d k) ^ 2 ≤ ∑ i : n, (d i) ^ 2 := by
      have hsplit2 := Finset.add_sum_erase Finset.univ (fun i ↦ (d i) ^ 2) (Finset.mem_univ k)
      have hcoeff : (d k) ^ 2 + (d k) ^ 2 / (N - 1) = (N / (N - 1)) * (d k) ^ 2 := by
        field_simp [hN1_pos.ne']; ring
      linarith
    have hsq_le : (d k) ^ 2 ≤ ((N - 1) / N) * ((H ^ 2).trace - (H.trace) ^ 2 / N) := by
      rw [← sum_sq_sub_mean_eq_trace_sq_sub hH]
      have hmul := mul_le_mul_of_nonneg_left htot
        (div_nonneg hN1_pos.le hN_pos.le)
      have hcancel : ((N - 1) / N) * ((N / (N - 1)) * (d k) ^ 2) = (d k) ^ 2 := by
        field_simp [hN_pos.ne', hN1_pos.ne']
      rwa [hcancel] at hmul
    have hdk_le : d k ≤ Real.sqrt (((N - 1) / N) * ((H ^ 2).trace - (H.trace) ^ 2 / N)) :=
      (le_abs_self (d k)).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le)
    dsimp only [d, μ] at hdk_le
    rw [hk] at hdk_le
    linarith

private lemma posSemidef_smul_one_sub_of_lambdaMax_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsSymm) {c : ℝ} (hc : lambdaMax H ≤ c) :
    (c • (1 : Matrix n n ℝ) - H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hx_norm : ‖x‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, dotProduct, sq]
    calc
      v ⬝ᵥ H *ᵥ v ≤ lambdaMax H * ‖x‖ ^ 2 := quadForm_le_lambdaMax_mul_norm_sq hH x
      _ ≤ c * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)
      _ = c * (v ⬝ᵥ v) := by rw [hx_norm]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- Nonnegativity of the eigenvalue variance
`0 ≤ ((nestedPH A B γ) ^ 2).trace - ((nestedPH A B γ).trace) ^ 2 / Fintype.card n`. -/
theorem trace_nestedPH_sq_sub_nonneg (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    0 ≤ ((nestedPH A B γ) ^ 2).trace - ((nestedPH A B γ).trace) ^ 2 / (Fintype.card n : ℝ) := by
  rw [← sum_sq_sub_mean_eq_trace_sq_sub (isSymm_nestedPH A B γ)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Pointwise eigenvalue-variance upper bound**: for every `A`, `B`, `γ` on a nonempty state
space, `lambdaMax (nestedPH A B γ) ≤ nestedPDeltaBar A B γ`. -/
theorem lambdaMax_nestedPH_le_nestedPDeltaBar (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    lambdaMax (nestedPH A B γ) ≤ nestedPDeltaBar A B γ := by
  rw [nestedPDeltaBar_def]
  exact lambdaMax_le_mean_add_sqrt_variance (isSymm_nestedPH A B γ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`,
`lambdaMax (nestedPH A B γ) ≤ nestedPFactor A B γ`. -/
theorem lambdaMax_nestedPH_le_nestedPFactor {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    lambdaMax (nestedPH A B γ) ≤ nestedPFactor A B γ :=
  le_min (lambdaMax_nestedPH_le_nestedPDeltaC hAB hγ)
    (lambdaMax_nestedPH_le_nestedPDeltaBar A B γ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `1 < nestedPFactor A B γ`. -/
theorem one_lt_nestedPFactor {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    1 < nestedPFactor A B γ :=
  (one_lt_lambdaMax_nestedPH hAB hγ).trans_le (lambdaMax_nestedPH_le_nestedPFactor hAB hγ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `0 < nestedPFactor A B γ`. -/
theorem nestedPFactor_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    0 < nestedPFactor A B γ :=
  zero_lt_one.trans (one_lt_nestedPFactor hAB hγ)

/-- Under `IsControllableClosedLHP A B`, `nestedPDeltaBar A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedPDeltaBar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (nestedPDeltaBar A B) (Set.Ioi 0) := by
  let S : Set ℝ := Set.Ioi 0
  set N : ℝ := (Fintype.card n : ℝ)
  let M : ℝ → Matrix n n ℝ :=
    fun γ ↦ (2 * N * γ) • (nestedPDeriv A B γ * (nestedP A B γ)⁻¹)
  have hdet : ∀ γ ∈ S, (nestedP A B γ).det ≠ 0 := fun _ hγ ↦ (posDef_nestedP hAB hγ).det_pos.ne'
  have hscale_rat : IsRationalFunctionOn (fun γ : ℝ ↦ 2 * N * γ) S :=
    ((isRationalFunctionOn_id S).const_mul (2 * N)).congr fun _ _ ↦ by ring
  have hM_rat : IsRationalMatrixOn M S :=
    IsRationalMatrixOn.smul hscale_rat
      ((isRationalMatrixOn_nestedPDeriv hAB).mul ((isRationalMatrixOn_nestedP hAB).inv hdet))
  have hM2_rat : IsRationalMatrixOn (fun γ ↦ (M γ) ^ 2) S :=
    (hM_rat.mul hM_rat).congr fun _ _ ↦ (sq _).symm
  have htr_cont : ContinuousOn (fun γ ↦ (M γ).trace) S := fun _ hγ ↦
    ((isRationalFunctionOn_finset_sum Finset.univ
      fun i _ ↦ (isRationalMatrixOn_iff.mp hM_rat) i i).differentiableAt
        isOpen_Ioi hγ).continuousAt.continuousWithinAt
  have htr2_cont : ContinuousOn (fun γ ↦ ((M γ) ^ 2).trace) S := fun _ hγ ↦
    ((isRationalFunctionOn_finset_sum Finset.univ
      fun i _ ↦ (isRationalMatrixOn_iff.mp hM2_rat) i i).differentiableAt
        isOpen_Ioi hγ).continuousAt.continuousWithinAt
  let barR : ℝ → ℝ := fun γ ↦
    (M γ).trace / N + Real.sqrt (((N - 1) / N) * (((M γ) ^ 2).trace - ((M γ).trace) ^ 2 / N))
  have hbar_cont : ContinuousOn barR S :=
    (htr_cont.div_const N).add
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.mul (htr2_cont.sub ((htr_cont.pow 2).div_const N))))
  refine hbar_cont.congr fun γ hγ ↦ ?_
  dsimp only [barR, M, N]
  rw [nestedPDeltaBar_def, trace_nestedPH hAB hγ, trace_nestedPH_sq hAB hγ]

/-- Under `IsControllableClosedLHP A B`, `nestedPFactor A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedPFactor {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    ContinuousOn (nestedPFactor A B) (Set.Ioi 0) := by
  have hfun : nestedPFactor A B = fun γ ↦ min (nestedPDeltaC A B) (nestedPDeltaBar A B γ) :=
    funext (nestedPFactor_def A B)
  rw [hfun]
  exact continuous_min.comp_continuousOn
    (continuousOn_const.prodMk (continuousOn_nestedPDeltaBar hAB))

/-- Loewner upper bound `(nestedPFactor A B γ • 1 - nestedPH A B γ).PosSemidef` for `0 < γ`. -/
theorem posSemidef_nestedPFactor_smul_one_sub_nestedPH {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPFactor A B γ • (1 : Matrix n n ℝ) - nestedPH A B γ).PosSemidef :=
  posSemidef_smul_one_sub_of_lambdaMax_le (isSymm_nestedPH A B γ)
    (lambdaMax_nestedPH_le_nestedPFactor hAB hγ)

/-- Scaled Loewner upper bound
`(nestedPFactor A B γ • nestedP A B γ -
  (2 * Fintype.card n * γ) • nestedPDeriv A B γ).PosSemidef`. -/
theorem posSemidef_nestedPFactor_smul_nestedP_sub_two_card_smul_nestedPDeriv
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedPFactor A B γ • nestedP A B γ -
      (2 * (Fintype.card n : ℝ) * γ) • nestedPDeriv A B γ).PosSemidef := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  rw [← sqrt_mul_smul_one_sub_nestedPH_mul_conjTranspose hAB hγ (nestedPFactor A B γ)]
  exact (posSemidef_nestedPFactor_smul_one_sub_nestedPH hAB hγ).mul_mul_conjTranspose_same
    (CFC.sqrt (nestedP A B γ))

/-- **Pointwise Loewner derivative upper bound**: under `IsControllableClosedLHP A B` and `0 < γ`,
`((nestedPFactor A B γ / (2 * Fintype.card n * γ)) • nestedP A B γ - nestedPDeriv A B γ)` is
positive semidefinite. -/
theorem posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      nestedPDeriv A B γ).PosSemidef := by
  set s : ℝ := 2 * (Fintype.card n : ℝ) * γ
  have hs_pos : 0 < s := by
    have hN : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hsmul : s⁻¹ • (nestedPFactor A B γ • nestedP A B γ - s • nestedPDeriv A B γ) =
      (nestedPFactor A B γ / s) • nestedP A B γ - nestedPDeriv A B γ := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, div_eq_inv_mul]
  rw [← hsmul]
  exact (posSemidef_nestedPFactor_smul_nestedP_sub_two_card_smul_nestedPDeriv hAB hγ).smul
    (inv_nonneg.mpr hs_pos.le)

/-- **Uniform comparison Loewner bound**: under `IsControllableClosedLHP A B` and `0 < γ`,
`((nestedPDeltaC A B / (2 * Fintype.card n * γ)) • nestedP A B γ -
  (nestedPFactor A B γ / (2 * Fintype.card n * γ)) • nestedP A B γ)` is positive semidefinite. -/
theorem posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      (nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ).PosSemidef := by
  set s : ℝ := 2 * (Fintype.card n : ℝ) * γ
  have hs_pos : 0 < s := by
    have hN : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hsub : (nestedPDeltaC A B / s) • nestedP A B γ -
      (nestedPFactor A B γ / s) • nestedP A B γ =
      ((nestedPDeltaC A B - nestedPFactor A B γ) / s) • nestedP A B γ := by
    rw [← sub_smul, sub_div]
  rw [hsub]
  exact (posDef_nestedP hAB hγ).posSemidef.smul
    (div_nonneg (sub_nonneg.mpr (nestedPFactor_le_nestedPDeltaC A B γ)) hs_pos.le)

/-- **Uniform Loewner derivative upper bound**: under `IsControllableClosedLHP A B` and `0 < γ`,
`((nestedPDeltaC A B / (2 * Fintype.card n * γ)) • nestedP A B γ - nestedPDeriv A B γ)` is
positive semidefinite. -/
theorem posSemidef_div_nestedPDeltaC_smul_nestedP_sub_nestedPDeriv
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      nestedPDeriv A B γ).PosSemidef := by
  set s : ℝ := 2 * (Fintype.card n : ℝ) * γ
  have hadd : ((nestedPDeltaC A B / s) • nestedP A B γ -
        (nestedPFactor A B γ / s) • nestedP A B γ) +
      ((nestedPFactor A B γ / s) • nestedP A B γ - nestedPDeriv A B γ) =
      (nestedPDeltaC A B / s) • nestedP A B γ - nestedPDeriv A B γ := sub_add_sub_cancel _ _ _
  rw [← hadd]
  exact (posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP hAB hγ).add
    (posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hAB hγ)

/-- **Complete two-sided Loewner derivative chain** in `nestedPDeriv` form: under
`IsControllableClosedLHP A B`, `0 < nestedPDeltaC A B`, and for every `γ > 0`,
`0 < nestedPFactor A B γ` together with
$\frac{P}{2n\gamma} < \frac{\mathrm{d}P}{\mathrm{d}\gamma} \le \frac{f(\gamma)P}{2n\gamma} \le
\frac{\delta_{\mathrm{c}}P}{2n\gamma}$. -/
theorem nestedPDeriv_bounds {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    0 < nestedPDeltaC A B ∧
      ∀ γ > 0,
        0 < nestedPFactor A B γ ∧
          (nestedPDeriv A B γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef ∧
          ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            nestedPDeriv A B γ).PosSemidef ∧
          ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            (nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) •
              nestedP A B γ).PosSemidef :=
  ⟨nestedPDeltaC_pos hAB, fun _ hγ ↦
    ⟨nestedPFactor_pos hAB hγ,
      posDef_nestedPDeriv_sub_div hAB hγ,
      posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hAB hγ,
      posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP hAB hγ⟩⟩

section L2DerivChain

open scoped Matrix.Norms.L2Operator

/-- Strict Loewner derivative lower bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.L2Operator`. -/
theorem posDef_deriv_nestedP_sub_div_l2 {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (deriv (nestedP A B) γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef := by
  rw [← nestedPDeriv_eq_deriv_l2 hAB hγ]
  exact posDef_nestedPDeriv_sub_div hAB hγ

/-- Pointwise Loewner derivative upper bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.L2Operator`. -/
theorem posSemidef_div_nestedPFactor_smul_nestedP_sub_deriv_l2
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      deriv (nestedP A B) γ).PosSemidef := by
  rw [← nestedPDeriv_eq_deriv_l2 hAB hγ]
  exact posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hAB hγ

/-- Uniform Loewner derivative upper bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.L2Operator`. -/
theorem posSemidef_div_nestedPDeltaC_smul_nestedP_sub_deriv_l2
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      deriv (nestedP A B) γ).PosSemidef := by
  rw [← nestedPDeriv_eq_deriv_l2 hAB hγ]
  exact posSemidef_div_nestedPDeltaC_smul_nestedP_sub_nestedPDeriv hAB hγ

/-- Complete two-sided Loewner derivative chain for `deriv (nestedP A B) γ` under
`Matrix.Norms.L2Operator`. -/
theorem deriv_nestedP_bounds_l2 {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    0 < nestedPDeltaC A B ∧
      ∀ γ > 0,
        0 < nestedPFactor A B γ ∧
          (deriv (nestedP A B) γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef ∧
          ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            deriv (nestedP A B) γ).PosSemidef ∧
          ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            (nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) •
              nestedP A B γ).PosSemidef :=
  ⟨nestedPDeltaC_pos hAB, fun _ hγ ↦
    ⟨nestedPFactor_pos hAB hγ,
      posDef_deriv_nestedP_sub_div_l2 hAB hγ,
      posSemidef_div_nestedPFactor_smul_nestedP_sub_deriv_l2 hAB hγ,
      posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP hAB hγ⟩⟩

end L2DerivChain

section ElementwiseDerivChain

open scoped Matrix.Norms.Elementwise

/-- Strict Loewner derivative lower bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.Elementwise`. -/
theorem posDef_deriv_nestedP_sub_div_elementwise {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (deriv (nestedP A B) γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef := by
  rw [← nestedPDeriv_eq_deriv_elementwise hAB hγ]
  exact posDef_nestedPDeriv_sub_div hAB hγ

/-- Pointwise Loewner derivative upper bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.Elementwise`. -/
theorem posSemidef_div_nestedPFactor_smul_nestedP_sub_deriv_elementwise
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      deriv (nestedP A B) γ).PosSemidef := by
  rw [← nestedPDeriv_eq_deriv_elementwise hAB hγ]
  exact posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hAB hγ

/-- Uniform Loewner derivative upper bound for `deriv (nestedP A B) γ` under
`Matrix.Norms.Elementwise`. -/
theorem posSemidef_div_nestedPDeltaC_smul_nestedP_sub_deriv_elementwise
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
      deriv (nestedP A B) γ).PosSemidef := by
  rw [← nestedPDeriv_eq_deriv_elementwise hAB hγ]
  exact posSemidef_div_nestedPDeltaC_smul_nestedP_sub_nestedPDeriv hAB hγ

/-- Complete two-sided Loewner derivative chain for `deriv (nestedP A B) γ` under
`Matrix.Norms.Elementwise`. -/
theorem deriv_nestedP_bounds_elementwise {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    0 < nestedPDeltaC A B ∧
      ∀ γ > 0,
        0 < nestedPFactor A B γ ∧
          (deriv (nestedP A B) γ - (2 * (Fintype.card n : ℝ) * γ)⁻¹ • nestedP A B γ).PosDef ∧
          ((nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            deriv (nestedP A B) γ).PosSemidef ∧
          ((nestedPDeltaC A B / (2 * (Fintype.card n : ℝ) * γ)) • nestedP A B γ -
            (nestedPFactor A B γ / (2 * (Fintype.card n : ℝ) * γ)) •
              nestedP A B γ).PosSemidef :=
  ⟨nestedPDeltaC_pos hAB, fun _ hγ ↦
    ⟨nestedPFactor_pos hAB hγ,
      posDef_deriv_nestedP_sub_div_elementwise hAB hγ,
      posSemidef_div_nestedPFactor_smul_nestedP_sub_deriv_elementwise hAB hγ,
      posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP hAB hγ⟩⟩

end ElementwiseDerivChain

end EigenvalueVarianceAndLoewnerChain

/-! ### 7. Concrete `Fin 2` Non-Vacuity Witness -/

section FinTwoWitness

/-- Concrete `Fin 2` non-vacuity witness: there exists a controllable `2 × 2` system `(A, B)` in the
closed left-half plane (not on the imaginary axis) satisfying `1 < nestedPDeltaC A B`,
`ContinuousOn (nestedPFactor A B) (Set.Ioi 0)`, and the complete two-sided Loewner derivative chain
for all `γ > 0`. -/
theorem exists_fin_two_nestedPDeriv_bounds :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsControllableClosedLHP A B ∧
        ¬ IsControllableImagAxis A B ∧
        1 < nestedPDeltaC A B ∧
        ContinuousOn (nestedPFactor A B) (Set.Ioi 0) ∧
        ∀ γ > 0,
          1 < nestedPFactor A B γ ∧
            (nestedPDeriv A B γ - (4 * γ)⁻¹ • nestedP A B γ).PosDef ∧
            ((nestedPFactor A B γ / (4 * γ)) • nestedP A B γ -
              nestedPDeriv A B γ).PosSemidef ∧
            ((nestedPDeltaC A B / (4 * γ)) • nestedP A B γ -
              (nestedPFactor A B γ / (4 * γ)) • nestedP A B γ).PosSemidef := by
  obtain ⟨A, B, hCLHP, hnotIA, _, _⟩ := exists_fin_two_isControllableClosedLHP_not_imagAxis
  refine ⟨A, B, hCLHP, hnotIA, one_lt_nestedPDeltaC hCLHP, continuousOn_nestedPFactor hCLHP,
    fun γ hγ ↦ ?_⟩
  have h4 : (2 * (Fintype.card (Fin 2) : ℝ) * γ) = 4 * γ := by
    rw [Fintype.card_fin]; push_cast; ring
  refine ⟨one_lt_nestedPFactor hCLHP hγ, ?_, ?_, ?_⟩
  · simpa only [h4] using posDef_nestedPDeriv_sub_div hCLHP hγ
  · simpa only [h4] using posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hCLHP hγ
  · simpa only [h4] using posSemidef_div_nestedPDeltaC_sub_div_nestedPFactor_smul_nestedP hCLHP hγ

end FinTwoWitness

end Papers.arxiv_2609_07281
