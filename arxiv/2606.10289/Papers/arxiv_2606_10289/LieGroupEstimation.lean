module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clark Taylor, "Improved Representation of
   Matrix Lie Group Operations through Tensor Notation", arXiv:2606.10289 (v1),
   https://arxiv.org/abs/2606.10289. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2606_10289.TensorCalculus
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Matrix Lie Group Operations and Tensor Derivatives for Estimation

This module formalizes Section III and Section IV,
Equations (15)–(30), of Clark N. Taylor, *Improved Representation of Matrix Lie Group Operations
through Tensor Notation* (`arXiv:2606.10289v1`):

1. **Matrix Lie Group Fundamentals and the $U(1)$ Unit Circle Example** (Section III):
   - Group closure, identity, inverse, and right-perturbation structure (Equations (15)–(17)).
   - The $U(1)$ unit-circle Lie group in $\mathbb{C}$ (Section III.B.1 and Figure 1
     `\label{fig:lie_exp_log_relationship}`): unit-circle identity and closure (`norm_u1_one`,
     `norm_u1_mul`), Lie algebra synthesis `u1Hat` ($\theta^\wedge = \theta i$), projection `u1Vee`
     ($(\theta i)^\vee = \theta$), exponential `u1Exp` ($\mathrm{Exp}(\theta) = \cos\theta +
     i\sin\theta$), principal logarithm `u1Log` with local inverse identities (`u1Log_u1Exp`,
     `u1Exp_u1Log`), conjugation inversion $(a + bi)^{-1} = a - bi$ for $a^2 + b^2 = 1$, and local
     movement $V \cdot \mathrm{Exp}(d)$ with its tangent derivative at $d = 0$.
   - Matrix exponential power-series convergence (Equation (18) `\label{eq:exponentiation}`),
     first-order linearization $\exp(\mathfrak{v}) \approx \mathbf{I} + \mathfrak{v}$ at the origin
     (`hasDerivAt_matrix_exp_smul_zero`), finite-dimensional Fréchet derivative assembly from
     coordinate partial derivatives (`hasFDerivAt_of_differentiableAt_of_hasDerivAt_single`), and
     global differentiability / origin Fréchet derivative of `lieExp` (`differentiable_lieExp`,
     `hasFDerivAt_lieExp_zero`).
2. **Tensor Hat, Vee, and Matrix Lie Group Estimation Derivatives** (Section IV
   `\label{s:TandMLGs}`):
   - Linear subspace synthesis `lieHat` ($\mathfrak{v}_{jk} = v_i \mathcal{B}_{ijk}$, Equations
     (19)–(20) `\label{eq:defineHat}`), projection `lieVee` ($v_i = (\mathbf{P}^{-1})_{ij}
     \mathcal{B}_{jkl}\mathfrak{v}_{kl}$), and composite exponential `lieExp`
     ($\mathrm{Exp}(\mathbf{v}) = \exp(\mathbf{v}^\wedge)$).
   - State-manifold estimation derivatives (Section IV.B.1 `\label{sss:stateManifold}`, Equations
     (21)–(29)): linearized residual `linearizedEstResidual`, right/left difference matrices
     `rightDiffMatrix` and `leftDiffMatrix`, predicted measurement `stateMeasPred`, chain-rule
     contraction `hasDerivAt_stateMeasPred` (Equation (24)), element-by-element matrix-vector
     derivative `hasDerivAt_mul_matrix_mulVec` (Equation (25) `\label{eq:derivUVw}`), local
     perturbation derivative `hasDerivAt_mul_diffMatrix_mulVec` (Equation (26)
     `\label{eq:derivUVDw}`), identity tangent derivative of $\mathrm{Exp}$ at $\mathbf{d} = 0$
     (`hasDerivAt_lieExp_zero`, Equation (27)), closed-form Lie algebra basis contraction
     `hasDerivAt_mul_lieExp_mulVec_zero` (Equation (28)), composed state-measurement Lie derivative
     `hasDerivAt_stateMeasPred_lieExp_zero`, and manifold retraction update `lieStateUpdate`
     (Equation (29)).
   - Measurement-manifold $\mathrm{Log}$-derivative pseudo-inverse tensor (Section IV.B.2
     `\label{sss:measManifold}`, Equations (22) and (30) `\label{eq:LogManifoldMeas}`): forward
     derivative Gram matrix `derivGramMatrix`,
     pseudo-inverse tensor `logDerivPseudoInverse`, Kronecker-delta left-inverse identity on the
     tangent plane, algebraic tangent-vector recovery `logDerivPseudoInverse_tangent_consistency`,
     equivalence with the vectorized Moore–Penrose pseudoinverse
     `logDerivPseudoInverse_eq_pinv_mulVec`, least-squares optimality over arbitrary ambient matrix
     perturbations, and analytic chain-rule theorems linking `logDerivPseudoInverse` to the Fréchet
     and curve derivatives of any local left-inverse `Log` of `Exp`
     (`fderiv_log_eq_logDerivPseudoInverse_on_tangent`,
     `hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse`,
     `hasDerivAt_log_comp_curve_of_hasDerivAt`, `hasDerivAt_log_comp_of_tangent_deriv`).

## Main declarations

- `Papers.arxiv_2606_10289.u1Hat`, `Papers.arxiv_2606_10289.u1Vee`,
  `Papers.arxiv_2606_10289.u1Exp`, `Papers.arxiv_2606_10289.u1Log`,
  `Papers.arxiv_2606_10289.u1Log_u1Exp`, `Papers.arxiv_2606_10289.u1Exp_u1Log`,
  `Papers.arxiv_2606_10289.norm_u1_one`, `Papers.arxiv_2606_10289.norm_u1_mul`,
  `Papers.arxiv_2606_10289.u1Exp_eq_cos_add_sin`, `Papers.arxiv_2606_10289.norm_u1Exp`,
  `Papers.arxiv_2606_10289.u1_inv_eq_sub_im`,
  `Papers.arxiv_2606_10289.hasDerivAt_u1LocalMove_re_zero`,
  `Papers.arxiv_2606_10289.hasDerivAt_u1LocalMove_im_zero`
- `Papers.arxiv_2606_10289.hasSum_matrix_exp_entry`,
  `Papers.arxiv_2606_10289.hasDerivAt_matrix_exp_smul_zero`,
  `Papers.arxiv_2606_10289.hasFDerivAt_of_differentiableAt_of_hasDerivAt_single`,
  `Papers.arxiv_2606_10289.lieHat`, `Papers.arxiv_2606_10289.lieVee`,
  `Papers.arxiv_2606_10289.lieExp`, `Papers.arxiv_2606_10289.differentiable_lieExp`,
  `Papers.arxiv_2606_10289.hasFDerivAt_lieExp_zero`,
  `Papers.arxiv_2606_10289.lieVee_lieHat`,
  `Papers.arxiv_2606_10289.lieHat_lieVee_of_mem_span`
- `Papers.arxiv_2606_10289.linearizedEstResidual`,
  `Papers.arxiv_2606_10289.rightDiffMatrix`, `Papers.arxiv_2606_10289.leftDiffMatrix`,
  `Papers.arxiv_2606_10289.stateMeasPred`,
  `Papers.arxiv_2606_10289.hasDerivAt_stateMeasPred`,
  `Papers.arxiv_2606_10289.hasDerivAt_mul_matrix_mulVec`,
  `Papers.arxiv_2606_10289.hasDerivAt_mul_diffMatrix_mulVec`,
  `Papers.arxiv_2606_10289.hasDerivAt_lieExp_zero`,
  `Papers.arxiv_2606_10289.hasDerivAt_mul_lieExp_mulVec_zero`,
  `Papers.arxiv_2606_10289.hasDerivAt_stateMeasPred_lieExp_zero`,
  `Papers.arxiv_2606_10289.lieStateUpdate`
- `Papers.arxiv_2606_10289.derivGramMatrix`,
  `Papers.arxiv_2606_10289.logDerivPseudoInverse`,
  `Papers.arxiv_2606_10289.sum_logDerivPseudoInverse_mul`,
  `Papers.arxiv_2606_10289.sum_logDerivPseudoInverse_mul_dExp`,
  `Papers.arxiv_2606_10289.logDerivPseudoInverse_tangent_consistency`,
  `Papers.arxiv_2606_10289.logDerivPseudoInverse_eq_pinv_mulVec`,
  `Papers.arxiv_2606_10289.subspaceLeastSquaresObj_logDerivPseudoInverse_le`,
  `Papers.arxiv_2606_10289.fderiv_log_eq_logDerivPseudoInverse_on_tangent`,
  `Papers.arxiv_2606_10289.hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse`,
  `Papers.arxiv_2606_10289.hasDerivAt_log_comp_curve_of_hasDerivAt`,
  `Papers.arxiv_2606_10289.hasDerivAt_log_comp_of_tangent_deriv`

## Source correspondence

- `main.tex` (`arXiv:2606.10289v1`), Sections III and IV
  (Equations (15)–(30)):
  - Section III.A–B, Equations (15)–(17) and Figure 1 (`\label{fig:lie_exp_log_relationship}`,
    lines 332–482): `norm_u1_one`, `norm_u1_mul`, `u1Hat`, `u1Vee`, `u1Exp`, `u1Log`,
    `u1Log_u1Exp`, `u1Exp_u1Log`, `u1Vee_u1Hat`, `u1Hat_u1Vee`, `u1Exp_eq_cos_add_sin`,
    `norm_u1Exp`, `u1_inv_eq_sub_im`, `hasDerivAt_u1LocalMove_re_zero`,
    `hasDerivAt_u1LocalMove_im_zero`.
  - Section III.C (`\label{ss:mlgroups}`, lines 484–494), Equation (18): `hasSum_matrix_exp_entry`,
    `hasDerivAt_matrix_exp_smul_zero`.
  - Section IV.A, Equations (19)–(20) (`\label{eq:defineHat}`, lines 499–516): `lieHat`,
    `lieVee`, `lieExp`, `differentiable_lieExp`, `hasFDerivAt_lieExp_zero`, `lieVee_lieHat`,
    `lieHat_lieVee_of_mem_span`.
  - Section IV.B, Equations (21)–(22) (`\label{eq:LinearizedBasicEst}`, lines 517–535):
    `linearizedEstResidual`, `rightDiffMatrix`,
    `leftDiffMatrix`.
  - Section IV.B.1 (`\label{sss:stateManifold}`, lines 536–582), Equations (23)–(29):
    `stateMeasPred`, `hasDerivAt_stateMeasPred`, `hasDerivAt_mul_matrix_mulVec`,
    `hasDerivAt_mul_diffMatrix_mulVec`, `hasDerivAt_lieExp_zero`,
    `hasDerivAt_mul_lieExp_mulVec_zero`, `hasDerivAt_stateMeasPred_lieExp_zero`,
    `lieStateUpdate`.
  - Section IV.B.2 (`\label{sss:measManifold}`, lines 583–599), Equation (30):
    `derivGramMatrix`, `logDerivPseudoInverse`,
    `sum_logDerivPseudoInverse_mul`, `sum_logDerivPseudoInverse_mul_dExp`,
    `logDerivPseudoInverse_tangent_consistency`, `logDerivPseudoInverse_eq_pinv_mulVec`,
    `subspaceLeastSquaresObj_logDerivPseudoInverse_le`,
    `fderiv_log_eq_logDerivPseudoInverse_on_tangent`,
    `hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse`,
    `hasDerivAt_log_comp_curve_of_hasDerivAt`, `hasDerivAt_log_comp_of_tangent_deriv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2606_10289

/-! ### 1. The $U(1)$ Unit-Circle Lie Group Example -/

section U1Example

/-- The hat operator `θ^∧ = 0 + θ i` mapping a real angle `θ : ℝ` to the purely imaginary Lie
algebra `i ℝ ⊂ ℂ` of the complex unit circle `U(1)`. -/
def u1Hat (θ : ℝ) : ℂ :=
  (θ : ℂ) * Complex.I

/-- Definitional unfolding of `u1Hat`. -/
theorem u1Hat_def (θ : ℝ) :
    u1Hat θ = (θ : ℂ) * Complex.I :=
  rfl

@[simp, grind =]
theorem u1Hat_re (θ : ℝ) :
    (u1Hat θ).re = 0 := by
  simp [u1Hat_def]

@[simp, grind =]
theorem u1Hat_im (θ : ℝ) :
    (u1Hat θ).im = θ := by
  simp [u1Hat_def]

/-- The vee operator `z^∨ = Im(z)` projecting a complex number `z : ℂ` onto the real coordinate of
the tangent line `i ℝ` at `1 + 0 i`. -/
def u1Vee (z : ℂ) : ℝ :=
  z.im

/-- Definitional unfolding of `u1Vee`. -/
theorem u1Vee_def (z : ℂ) :
    u1Vee z = z.im :=
  rfl

@[simp, grind =]
theorem u1Vee_u1Hat (θ : ℝ) :
    u1Vee (u1Hat θ) = θ := by
  simp [u1Vee_def]

/-- For any element `z` of the $U(1)$ Lie algebra (`z.re = 0`), `u1Hat (u1Vee z) = z`. -/
theorem u1Hat_u1Vee {z : ℂ} (hz : z.re = 0) :
    u1Hat (u1Vee z) = z := by
  apply Complex.ext
  · simp [hz]
  · simp [u1Vee_def]

/-- The composite exponential map `Exp(θ) = exp(θ^∧) = e^{i θ}` mapping a real scalar `θ : ℝ` to
the unit circle in `ℂ`. -/
def u1Exp (θ : ℝ) : ℂ :=
  Complex.exp (u1Hat θ)

/-- Definitional unfolding of `u1Exp`. -/
theorem u1Exp_def (θ : ℝ) :
    u1Exp θ = Complex.exp (u1Hat θ) :=
  rfl

@[simp]
theorem u1Exp_zero :
    u1Exp 0 = 1 := by
  simp [u1Exp_def, u1Hat_def]

/-- Euler's formula `Exp(θ) = cos θ + i sin θ` for the $U(1)$ Lie group exponential map. -/
theorem u1Exp_eq_cos_add_sin (θ : ℝ) :
    u1Exp θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [u1Exp_def, u1Hat_def, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Every image `u1Exp θ` lies on the unit circle `|z| = 1` in the complex plane. -/
@[simp]
theorem norm_u1Exp (θ : ℝ) :
    ‖u1Exp θ‖ = 1 := by
  rw [u1Exp_def, u1Hat_def]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- The complex identity `1 + 0 i` lies on the unit circle `U(1)`. -/
theorem norm_u1_one :
    ‖(1 : ℂ)‖ = 1 :=
  norm_one

/-- Closure of the unit circle `U(1)` under complex multiplication: if `‖z‖ = 1` and `‖w‖ = 1`,
then `‖z * w‖ = 1`. -/
theorem norm_u1_mul {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z * w‖ = 1 := by
  rw [norm_mul, hz, hw, mul_one]

/-- The principal $U(1)$ logarithm `Log(z) = arg(z)` mapping a complex number on the unit circle to
its principal angle in `(-π, π]`. -/
def u1Log (z : ℂ) : ℝ :=
  Complex.arg z

/-- Definitional unfolding of `u1Log`. -/
theorem u1Log_def (z : ℂ) :
    u1Log z = Complex.arg z :=
  rfl

/-- Left-inverse identity `Log(Exp(θ)) = θ` for any angle `θ ∈ (-π, π]`. -/
theorem u1Log_u1Exp {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) :
    u1Log (u1Exp θ) = θ := by
  rw [u1Log_def, u1Exp_def, u1Hat_def, Complex.arg_exp_mul_I]
  exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hlo, by linarith⟩

/-- Right-inverse identity `Exp(Log(z)) = z` for any element `z` on the unit circle `‖z‖ = 1`. -/
theorem u1Exp_u1Log {z : ℂ} (hz : ‖z‖ = 1) :
    u1Exp (u1Log z) = z := by
  simpa [u1Exp_def, u1Hat_def, u1Log_def, hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Inverse formula `(a + b i)⁻¹ = a - b i` for any element `a + b i` on the unit circle
(`a^2 + b^2 = 1`). -/
theorem u1_inv_eq_sub_im {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ = (a : ℂ) - (b : ℂ) * Complex.I := by
  have hprod :
      ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) = 1 := by
    calc ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I)
        = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = 1 := by rw [hab, Complex.ofReal_one]
  exact inv_eq_of_mul_eq_one_right hprod

/-- Local movement `V * u1Exp d` around an element `V` on the unit circle remains on the unit
circle. -/
theorem norm_u1LocalMove {V : ℂ} (hV : ‖V‖ = 1) (d : ℝ) :
    ‖V * u1Exp d‖ = 1 := by
  rw [norm_mul, hV, norm_u1Exp, mul_one]

/-- The derivative of the real component `d ↦ (V * u1Exp d).re` of the local movement at `d = 0` is
`(V * i).re = -V.im`. -/
theorem hasDerivAt_u1LocalMove_re_zero (V : ℂ) :
    HasDerivAt (fun d : ℝ ↦ (V * u1Exp d).re) ((V * Complex.I).re) 0 := by
  have hexp :
      (fun d : ℝ ↦ (V * u1Exp d).re) =
        fun d : ℝ ↦ V.re * Real.cos d - V.im * Real.sin d := by
    funext d
    rw [u1Exp_eq_cos_add_sin]
    simp [Complex.mul_re, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hexp]
  have h1 := ((Real.hasDerivAt_cos 0).const_mul V.re).fun_sub
    ((Real.hasDerivAt_sin 0).const_mul V.im)
  have hval : V.re * -Real.sin 0 - V.im * Real.cos 0 = (V * Complex.I).re := by
    simp [Complex.mul_re]
  rwa [hval] at h1

/-- The derivative of the imaginary component `d ↦ (V * u1Exp d).im` of the local movement at
`d = 0` is `(V * i).im = V.re`. -/
theorem hasDerivAt_u1LocalMove_im_zero (V : ℂ) :
    HasDerivAt (fun d : ℝ ↦ (V * u1Exp d).im) ((V * Complex.I).im) 0 := by
  have hexp :
      (fun d : ℝ ↦ (V * u1Exp d).im) =
        fun d : ℝ ↦ V.re * Real.sin d + V.im * Real.cos d := by
    funext d
    rw [u1Exp_eq_cos_add_sin]
    simp [Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hexp]
  have h1 := ((Real.hasDerivAt_sin 0).const_mul V.re).fun_add
    ((Real.hasDerivAt_cos 0).const_mul V.im)
  have hval : V.re * Real.cos 0 + V.im * -Real.sin 0 = (V * Complex.I).im := by
    simp [Complex.mul_im]
  rwa [hval] at h1

end U1Example

/-! ### 2. Matrix Exponential Power Series, Hat/Vee Maps, and Tangent Derivative at Zero -/

section MatrixLieGroupSetup

variable {ι n : Type*}

/-- Entrywise power series convergence `exp(vlie)_{ij} = ∑_{k=0}^∞ (k!⁻¹) (vlie^k)_{ij}` for a real
square matrix `vlie : Matrix n n ℝ`. -/
theorem hasSum_matrix_exp_entry [Fintype n] [DecidableEq n] (vlie : Matrix n n ℝ) (i j : n) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * (vlie ^ k) i j) (exp vlie i j) := by
  have h := Matrix.exp_series_hasSum_exp_apply vlie i j
  have heq :
      (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (vlie ^ k) i j)) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * (vlie ^ k) i j := by
    funext k
    rw [Rat.smul_def]
    simp
  rwa [heq] at h

/-- First-order linearization of the matrix exponential: the directional derivative of
`t ↦ exp(t • vlie)_{jk}` at `t = 0` is `vlie_{jk}`, reflecting `exp(vlie) ≈ I + vlie` for small
`vlie`. -/
theorem hasDerivAt_matrix_exp_smul_zero [Fintype n] [DecidableEq n]
    (vlie : Matrix n n ℝ) (j k : n) :
    HasDerivAt (fun t : ℝ ↦ exp (t • vlie) j k) (vlie j k) 0 := by
  have hexp : HasDerivAt (fun t : ℝ ↦ exp (t • vlie)) (exp ((0 : ℝ) • vlie) * vlie) 0 :=
    hasDerivAt_exp_smul_const vlie 0
  simp only [zero_smul, exp_zero, one_mul] at hexp
  let e : Matrix n n ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ j k
      cont := continuous_id.matrix_elem j k }
  exact e.hasFDerivAt.comp_hasDerivAt 0 hexp

/-- The matrix Lie algebra hat operator `v^∧ = v_i B_{ijk}` mapping a vector `v : ι → ℝ` to a
matrix in the Lie algebra spanned by the basis tensor `B : ι → Matrix n n ℝ`. -/
def lieHat [Fintype ι] (B : ι → Matrix n n ℝ) (v : ι → ℝ) : Matrix n n ℝ :=
  tensorSynthesize B v

/-- Definitional unfolding of `lieHat`. -/
theorem lieHat_def [Fintype ι] (B : ι → Matrix n n ℝ) (v : ι → ℝ) :
    lieHat B v = tensorSynthesize B v :=
  rfl

@[simp, grind =]
theorem lieHat_apply [Fintype ι] (B : ι → Matrix n n ℝ) (v : ι → ℝ) (j k : n) :
    lieHat B v j k = ∑ i : ι, v i * B i j k :=
  tensorSynthesize_apply B v j k

@[simp]
theorem lieHat_zero [Fintype ι] (B : ι → Matrix n n ℝ) :
    lieHat B 0 = 0 :=
  tensorSynthesize_zero B

@[simp]
theorem lieHat_add [Fintype ι] (B : ι → Matrix n n ℝ) (u v : ι → ℝ) :
    lieHat B (u + v) = lieHat B u + lieHat B v :=
  tensorSynthesize_add B u v

@[simp]
theorem lieHat_smul [Fintype ι] (B : ι → Matrix n n ℝ) (a : ℝ) (v : ι → ℝ) :
    lieHat B (a • v) = a • lieHat B v :=
  tensorSynthesize_smul B a v

@[simp]
theorem lieHat_single [Fintype ι] [DecidableEq ι] (B : ι → Matrix n n ℝ) (i : ι) (a : ℝ) :
    lieHat B (Pi.single i a) = a • B i :=
  tensorSynthesize_single B i a

/-- The matrix Lie algebra vee operator `vlie^∨_i = (P⁻¹)_{ij} B_{jkl} vlie_{kl}` projecting a
matrix `vlie : Matrix n n ℝ` onto the coordinate vector of the Lie algebra basis `B`. -/
def lieVee [Fintype ι] [DecidableEq ι] [Fintype n]
    (B : ι → Matrix n n ℝ) (vlie : Matrix n n ℝ) : ι → ℝ :=
  tensorProject B vlie

/-- Definitional unfolding of `lieVee`. -/
theorem lieVee_def [Fintype ι] [DecidableEq ι] [Fintype n]
    (B : ι → Matrix n n ℝ) (vlie : Matrix n n ℝ) :
    lieVee B vlie = tensorProject B vlie :=
  rfl

@[simp, grind =]
theorem lieVee_apply [Fintype ι] [DecidableEq ι] [Fintype n] (B : ι → Matrix n n ℝ)
    (vlie : Matrix n n ℝ) (i : ι) :
    lieVee B vlie i =
      ∑ j : ι, ∑ k : n, ∑ l : n, (basisGramMatrix B)⁻¹ i j * B j k l * vlie k l :=
  rfl

/-- Exactness of `lieVee ∘ lieHat`: when `basisGramMatrix B` is invertible, `(v^∧)^∨ = v`. -/
theorem lieVee_lieHat [Fintype ι] [DecidableEq ι] [Fintype n] {B : ι → Matrix n n ℝ}
    (hP : IsUnit (basisGramMatrix B)) (v : ι → ℝ) :
    lieVee B (lieHat B v) = v :=
  tensorProject_tensorSynthesize hP v

/-- Exactness of `lieHat ∘ lieVee` on the Lie algebra span: when `basisGramMatrix B` is invertible
and `vlie` lies in the span of `B`, `(vlie^∨)^∧ = vlie`. -/
theorem lieHat_lieVee_of_mem_span [Fintype ι] [DecidableEq ι] [Fintype n] {B : ι → Matrix n n ℝ}
    (hP : IsUnit (basisGramMatrix B)) {vlie : Matrix n n ℝ}
    (hvlie : vlie ∈ Submodule.span ℝ (Set.range B)) :
    lieHat B (lieVee B vlie) = vlie :=
  tensorSynthesize_tensorProject_of_mem_span hP hvlie

/-- The composite matrix Lie group exponential map `Exp(v) = exp(v^∧) = exp(v_i B_{ijk})`. -/
def lieExp [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (v : ι → ℝ) : Matrix n n ℝ :=
  exp (lieHat B v)

/-- Definitional unfolding of `lieExp`. -/
theorem lieExp_def [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (v : ι → ℝ) :
    lieExp B v = exp (lieHat B v) :=
  rfl

@[simp]
theorem lieExp_zero [Fintype ι] [Fintype n] [DecidableEq n] (B : ι → Matrix n n ℝ) :
    lieExp B 0 = 1 := by
  simp [lieExp_def]

/-- `lieExp B (-v)` and `lieExp B v` are mutual matrix inverses. -/
theorem lieExp_neg_mul_lieExp [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (v : ι → ℝ) :
    lieExp B (-v) * lieExp B v = 1 := by
  have hneg : lieHat B (-v) = -lieHat B v := by
    simpa using lieHat_smul B (-1 : ℝ) v
  rw [lieExp_def, lieExp_def, hneg, Matrix.exp_neg_mul_exp]

/-- Every matrix `lieExp B v` is invertible (`IsUnit (lieExp B v)`). -/
theorem isUnit_lieExp [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (v : ι → ℝ) :
    IsUnit (lieExp B v) :=
  Matrix.isUnit_exp (lieHat B v)

/-- The partial derivative of `D(d) = Exp(d)` with respect to `d_i` at `d = 0` is the Lie algebra
basis tensor entry `B_{ijk}`: `(∂Exp(d)_{jk} / ∂d_i)|_{d=0} = B_{ijk}`. -/
theorem hasDerivAt_lieExp_zero [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (i : ι) (j k : n) :
    HasDerivAt (fun t : ℝ ↦ lieExp B (t • Pi.single i 1) j k) (B i j k) 0 := by
  have heq :
      (fun t : ℝ ↦ lieExp B (t • Pi.single i 1) j k) =
        fun t : ℝ ↦ exp (t • B i) j k := by
    funext t
    rw [lieExp_def, lieHat_smul, lieHat_single, one_smul]
  rw [heq]
  exact hasDerivAt_matrix_exp_smul_zero (B i) j k

/-- Assembles the Fréchet derivative of a differentiable matrix-valued function
`F : (ι → ℝ) → Matrix r c ℝ` at `v` from its entrywise coordinate partial derivatives `D i j k`. -/
theorem hasFDerivAt_of_differentiableAt_of_hasDerivAt_single {r c : Type*}
    [Fintype ι] [DecidableEq ι] [Finite r] [Finite c]
    {F : (ι → ℝ) → Matrix r c ℝ} {D : ι → Matrix r c ℝ} {v : ι → ℝ}
    (hdiff : DifferentiableAt ℝ F v)
    (hpart : ∀ (i : ι) (j : r) (k : c),
      HasDerivAt (fun t : ℝ ↦ F (v + t • Pi.single i 1) j k) (D i j k) 0) :
    HasFDerivAt F (tensorSynthesizeLinear D).toContinuousLinearMap v := by
  have : Fintype r := Fintype.ofFinite r
  have : Fintype c := Fintype.ofFinite c
  have hL : HasFDerivAt F (fderiv ℝ F v) v := hdiff.hasFDerivAt
  have heq : fderiv ℝ F v = (tensorSynthesizeLinear D).toContinuousLinearMap := by
    ext u j k
    have hsingle : ∀ i : ι, fderiv ℝ F v (Pi.single i 1) j k = D i j k := by
      intro i
      have hγ :
          HasDerivAt (fun t : ℝ ↦ v + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
        simpa only [id, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add v
      let e : Matrix r c ℝ →L[ℝ] ℝ :=
        { toLinearMap := Matrix.entryLinearMap ℝ ℝ j k
          cont := continuous_id.matrix_elem j k }
      have heL : HasFDerivAt (fun x : ι → ℝ ↦ F x j k) (e.comp (fderiv ℝ F v))
          (v + (0 : ℝ) • Pi.single i 1) := by
        have hL0 : HasFDerivAt F (fderiv ℝ F v) (v + (0 : ℝ) • Pi.single i 1) := by
          simpa only [zero_smul, add_zero] using hL
        exact e.hasFDerivAt.comp (v + (0 : ℝ) • Pi.single i 1) hL0
      have hentry :
          HasDerivAt (fun t : ℝ ↦ F (v + t • Pi.single i 1) j k)
            (fderiv ℝ F v (Pi.single i 1) j k) 0 := by
        have hcomp := heL.comp_hasDerivAt (0 : ℝ) hγ
        exact hcomp
      exact hentry.unique (hpart i j k)
    have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', tensorSynthesizeLinear_apply, tensorSynthesize_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsingle i]
  rwa [heq] at hL

/-- The composite matrix Lie group exponential `lieExp B` is everywhere Fréchet differentiable on
`ι → ℝ`. -/
theorem differentiable_lieExp [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) :
    Differentiable ℝ (lieExp B) := by
  intro v
  have hexp : DifferentiableAt ℝ (exp : Matrix n n ℝ → Matrix n n ℝ) (lieHat B v) :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (lieHat B v)).differentiableAt
  have hlin : DifferentiableAt ℝ (tensorSynthesizeLinear B).toContinuousLinearMap v :=
    (tensorSynthesizeLinear B).toContinuousLinearMap.differentiableAt
  exact hexp.comp v hlin

/-- The Fréchet derivative of `lieExp B` at the origin `0 : ι → ℝ` is the Lie algebra synthesis map
`(tensorSynthesizeLinear B).toContinuousLinearMap`. -/
theorem hasFDerivAt_lieExp_zero [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) :
    HasFDerivAt (lieExp B) (tensorSynthesizeLinear B).toContinuousLinearMap 0 := by
  classical
  exact hasFDerivAt_of_differentiableAt_of_hasDerivAt_single (differentiable_lieExp B 0)
    fun i j k ↦ by simpa only [zero_add] using hasDerivAt_lieExp_zero B i j k

end MatrixLieGroupSetup

/-! ### 3. State-Manifold and Measurement-Manifold Estimation Derivatives -/

section EstimationDerivatives

variable {ι m n p q r s : Type*}

/-- Linearized estimation residual `y = z - (h(x̂) + H Δx)` about a state estimate `x̂`. -/
def linearizedEstResidual [Fintype n] (z hHat : m → ℝ) (H : Matrix m n ℝ) (Δx : n → ℝ) : m → ℝ :=
  z - (hHat + H *ᵥ Δx)

/-- Definitional unfolding of `linearizedEstResidual`. -/
theorem linearizedEstResidual_def [Fintype n] (z hHat : m → ℝ) (H : Matrix m n ℝ) (Δx : n → ℝ) :
    linearizedEstResidual z hHat H Δx = z - (hHat + H *ᵥ Δx) :=
  rfl

@[simp, grind =]
theorem linearizedEstResidual_apply [Fintype n] (z hHat : m → ℝ) (H : Matrix m n ℝ)
    (Δx : n → ℝ) (i : m) :
    linearizedEstResidual z hHat H Δx i = z i - (hHat i + (H *ᵥ Δx) i) :=
  rfl

/-- Right-multiplied Lie group difference matrix `D = V⁻¹ * W`, satisfying `W = V * D` when `V` is
invertible. -/
def rightDiffMatrix [Fintype n] [DecidableEq n] (V W : Matrix n n ℝ) : Matrix n n ℝ :=
  V⁻¹ * W

/-- Definitional unfolding of `rightDiffMatrix`. -/
theorem rightDiffMatrix_def [Fintype n] [DecidableEq n] (V W : Matrix n n ℝ) :
    rightDiffMatrix V W = V⁻¹ * W :=
  rfl

/-- For an invertible matrix `V`, `D = rightDiffMatrix V W` is the unique matrix satisfying
`W = V * D`. -/
theorem eq_rightDiffMatrix_iff_mul_eq [Fintype n] [DecidableEq n]
    {V W D : Matrix n n ℝ} (hV : IsUnit V) :
    D = rightDiffMatrix V W ↔ W = V * D := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [rightDiffMatrix_def]
  constructor
  · rintro rfl
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hdet, Matrix.one_mul]
  · rintro rfl
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdet, Matrix.one_mul]

/-- Left-multiplied Lie group difference matrix `D = W * V⁻¹`, satisfying `W = D * V` when `V` is
invertible. -/
def leftDiffMatrix [Fintype n] [DecidableEq n] (V W : Matrix n n ℝ) : Matrix n n ℝ :=
  W * V⁻¹

/-- Definitional unfolding of `leftDiffMatrix`. -/
theorem leftDiffMatrix_def [Fintype n] [DecidableEq n] (V W : Matrix n n ℝ) :
    leftDiffMatrix V W = W * V⁻¹ :=
  rfl

/-- For an invertible matrix `V`, `D = leftDiffMatrix V W` is the unique matrix satisfying
`W = D * V`. -/
theorem eq_leftDiffMatrix_iff_mul_eq [Fintype n] [DecidableEq n]
    {V W D : Matrix n n ℝ} (hV : IsUnit V) :
    D = leftDiffMatrix V W ↔ W = D * V := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rw [leftDiffMatrix_def]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdet, Matrix.mul_one]
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hdet, Matrix.mul_one]

/-- Predicted measurement function `h(V) = g(U * V *ᵥ w)` for a matrix state `V : Matrix p q ℝ`. -/
def stateMeasPred [Fintype p] [Fintype q]
    (g : (r → ℝ) → (s → ℝ)) (U : Matrix r p ℝ) (V : Matrix p q ℝ) (w : q → ℝ) : s → ℝ :=
  g ((U * V) *ᵥ w)

/-- Definitional unfolding of `stateMeasPred`. -/
theorem stateMeasPred_def [Fintype p] [Fintype q]
    (g : (r → ℝ) → (s → ℝ)) (U : Matrix r p ℝ) (V : Matrix p q ℝ) (w : q → ℝ) :
    stateMeasPred g U V w = g ((U * V) *ᵥ w) :=
  rfl

/-- Tensor derivative of `(U * V(v) *ᵥ w)_j` with respect to `v_k`:
`∂(U * V(v) *ᵥ w)_j / ∂v_k = ∑ l, ∑ m, U_{jl} * (∂V_{lm}/∂v_k) * w_m`. -/
theorem hasDerivAt_mul_matrix_mulVec [Fintype p] [Fintype q] [DecidableEq ι]
    (U : Matrix r p ℝ) {V : (ι → ℝ) → Matrix p q ℝ} {dV : p → q → ι → ℝ}
    (w : q → ℝ) (v : ι → ℝ) (j : r) (k : ι)
    (hV : ∀ (l : p) (m : q),
      HasDerivAt (fun t : ℝ ↦ V (v + t • Pi.single k 1) l m) (dV l m k) 0) :
    HasDerivAt
      (fun t : ℝ ↦ ((U * V (v + t • Pi.single k 1)) *ᵥ w) j)
      (∑ l : p, ∑ m : q, U j l * dV l m k * w m) 0 := by
  have hexpand :
      (fun t : ℝ ↦ ((U * V (v + t • Pi.single k 1)) *ᵥ w) j) =
        fun t : ℝ ↦ ∑ l : p, ∑ m : q, U j l * V (v + t • Pi.single k 1) l m * w m := by
    funext t
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hexpand]
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun m _ ↦ ?_
  exact ((hV l m).const_mul (U j l)).mul_const (w m)

/-- Chain rule for `h(v) = g(U * V(v) *ᵥ w)`:
`∂h_i/∂v_k = ∑ j, (∂g_i/∂y_j)|_{y = U V w} * (∑ l, ∑ m, U_{jl} * (∂V_{lm}/∂v_k) * w_m)`. -/
theorem hasDerivAt_stateMeasPred [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    [DecidableEq ι]
    {g : (r → ℝ) → (s → ℝ)} {dg : s → ((r → ℝ) →L[ℝ] ℝ)}
    (U : Matrix r p ℝ) {V : (ι → ℝ) → Matrix p q ℝ} {dV : p → q → ι → ℝ}
    (w : q → ℝ) (v : ι → ℝ) (i : s) (k : ι)
    (hg : HasFDerivAt (fun y : r → ℝ ↦ g y i) (dg i) ((U * V v) *ᵥ w))
    (hV : ∀ (l : p) (m : q),
      HasDerivAt (fun t : ℝ ↦ V (v + t • Pi.single k 1) l m) (dV l m k) 0) :
    HasDerivAt
      (fun t : ℝ ↦ stateMeasPred g U (V (v + t • Pi.single k 1)) w i)
      (∑ j : r, dg i (Pi.single j 1) * (∑ l : p, ∑ m : q, U j l * dV l m k * w m)) 0 := by
  have hinner :
      HasDerivAt (fun t : ℝ ↦ (U * V (v + t • Pi.single k 1)) *ᵥ w)
        (fun j : r ↦ ∑ l : p, ∑ m : q, U j l * dV l m k * w m) 0 := by
    have hfd :
        HasFDerivAt (fun t : ℝ ↦ (U * V (v + t • Pi.single k 1)) *ᵥ w)
          (ContinuousLinearMap.pi fun j : r ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (∑ l : p, ∑ m : q, U j l * dV l m k * w m)) 0 :=
      hasFDerivAt_pi'.mpr fun j ↦ (hasDerivAt_mul_matrix_mulVec U w v j k hV).hasFDerivAt
    simpa using hfd.hasDerivAt
  have hg' :
      HasFDerivAt (fun y : r → ℝ ↦ g y i) (dg i)
        ((U * V (v + (0 : ℝ) • Pi.single k 1)) *ᵥ w) := by
    simpa only [zero_smul, add_zero] using hg
  have hcomp := hg'.comp_hasDerivAt 0 hinner
  have hlin :
      dg i (fun j : r ↦ ∑ l : p, ∑ m : q, U j l * dV l m k * w m) =
        ∑ j : r, dg i (Pi.single j 1) * (∑ l : p, ∑ m : q, U j l * dV l m k * w m) := by
    have hpi :
        (fun j : r ↦ ∑ l : p, ∑ m : q, U j l * dV l m k * w m) =
          ∑ j : r, (∑ l : p, ∑ m : q, U j l * dV l m k * w m) • Pi.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hpi]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simpa only [stateMeasPred_def, Function.comp_def, hlin] using hcomp

/-- Tensor derivative of `(U * V * D(d) *ᵥ w)_j` with respect to a local movement vector `d_k`
around `V`:
`∂(U * V * D(d) *ᵥ w)_j / ∂d_k = ∑ l, ∑ m, ∑ n, U_{jl} * V_{lm} * (∂D_{mn}/∂d_k) * w_n`. -/
theorem hasDerivAt_mul_diffMatrix_mulVec [Fintype p] [Fintype q] [DecidableEq ι]
    (U : Matrix r p ℝ) (V : Matrix p q ℝ)
    {D : (ι → ℝ) → Matrix q q ℝ} {dD : q → q → ι → ℝ}
    (w : q → ℝ) (d : ι → ℝ) (j : r) (k : ι)
    (hD : ∀ (m n : q),
      HasDerivAt (fun t : ℝ ↦ D (d + t • Pi.single k 1) m n) (dD m n k) 0) :
    HasDerivAt
      (fun t : ℝ ↦ ((U * V * D (d + t • Pi.single k 1)) *ᵥ w) j)
      (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * dD m n k * w n) 0 := by
  have hmain := hasDerivAt_mul_matrix_mulVec (U * V) w d j k hD
  have hsum :
      (∑ m : q, ∑ n : q, (U * V) j m * dD m n k * w n) =
        ∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * dD m n k * w n := by
    calc (∑ m : q, ∑ n : q, (U * V) j m * dD m n k * w n)
        = ∑ m : q, ∑ l : p, ∑ n : q, U j l * V l m * dD m n k * w n := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * dD m n k * w n :=
          Finset.sum_comm
  rwa [hsum] at hmain

/-- Closed-form derivative of `(U * V * Exp(d) *ᵥ w)_j` at `d = 0` in terms of the Lie algebra
basis tensor `B`:
`(∂(U * V * Exp(d) *ᵥ w)_j / ∂d_k)|_{d=0} = ∑ l, ∑ m, ∑ n, U_{jl} * V_{lm} * B_{kmn} * w_n`. -/
theorem hasDerivAt_mul_lieExp_mulVec_zero [Fintype ι] [DecidableEq ι]
    [Fintype p] [Fintype q] [DecidableEq q]
    (B : ι → Matrix q q ℝ) (U : Matrix r p ℝ) (V : Matrix p q ℝ)
    (w : q → ℝ) (j : r) (k : ι) :
    HasDerivAt
      (fun t : ℝ ↦ ((U * V * lieExp B (t • Pi.single k 1)) *ᵥ w) j)
      (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) 0 := by
  have hmain := hasDerivAt_mul_diffMatrix_mulVec U V (D := lieExp B)
    (dD := fun m n k' ↦ B k' m n) w 0 j k (fun m n ↦ by
      simpa only [zero_add] using hasDerivAt_lieExp_zero B k m n)
  simpa only [zero_add] using hmain

/-- Combined chain rule for a predicted measurement `h(d) = g(U * (V * Exp(d)) *ᵥ w)` with respect
to a local Lie algebra coordinate `d_k` at `d = 0`:
`(∂h_i / ∂d_k)|_{d=0} = ∑ j, (∂g_i / ∂y_j)|_{y = U V w} *`
`(∑ l, ∑ m, ∑ n, U_{jl} V_{lm} B_{kmn} w_n)`. -/
theorem hasDerivAt_stateMeasPred_lieExp_zero [Fintype ι] [DecidableEq ι]
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    {g : (r → ℝ) → (s → ℝ)} {dg : s → ((r → ℝ) →L[ℝ] ℝ)}
    (B : ι → Matrix q q ℝ) (U : Matrix r p ℝ) (V : Matrix p q ℝ)
    (w : q → ℝ) (i : s) (k : ι)
    (hg : HasFDerivAt (fun y : r → ℝ ↦ g y i) (dg i) ((U * V) *ᵥ w)) :
    HasDerivAt
      (fun t : ℝ ↦ stateMeasPred g U (V * lieExp B (t • Pi.single k 1)) w i)
      (∑ j : r, dg i (Pi.single j 1) *
        (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n)) 0 := by
  have hinner :
      HasDerivAt (fun t : ℝ ↦ (U * (V * lieExp B (t • Pi.single k 1))) *ᵥ w)
        (fun j : r ↦ ∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) 0 := by
    have hfd :
        HasFDerivAt (fun t : ℝ ↦ (U * (V * lieExp B (t • Pi.single k 1))) *ᵥ w)
          (ContinuousLinearMap.pi fun j : r ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n)) 0 :=
      hasFDerivAt_pi'.mpr fun j ↦ by
        have hj := hasDerivAt_mul_lieExp_mulVec_zero B U V w j k
        simp only [Matrix.mul_assoc] at hj
        exact hj.hasFDerivAt
    simpa using hfd.hasDerivAt
  have hg' :
      HasFDerivAt (fun y : r → ℝ ↦ g y i) (dg i)
        ((U * (V * lieExp B ((0 : ℝ) • Pi.single k 1))) *ᵥ w) := by
    simpa only [zero_smul, lieExp_zero, Matrix.mul_one] using hg
  have hcomp := hg'.comp_hasDerivAt 0 hinner
  have hlin :
      dg i (fun j : r ↦ ∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) =
        ∑ j : r, dg i (Pi.single j 1) *
          (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) := by
    have hpi :
        (fun j : r ↦ ∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) =
          ∑ j : r,
            (∑ l : p, ∑ m : q, ∑ n : q, U j l * V l m * B k m n * w n) •
              Pi.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hpi]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simpa only [stateMeasPred_def, Function.comp_def, hlin] using hcomp

/-- Manifold retraction update `V⁺ = V⁻ * Exp(d)` applying a Lie algebra step `d : ι → ℝ` to the
current matrix Lie group state estimate `V⁻`. -/
def lieStateUpdate [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (V : Matrix n n ℝ) (d : ι → ℝ) : Matrix n n ℝ :=
  V * lieExp B d

/-- Definitional unfolding of `lieStateUpdate`. -/
theorem lieStateUpdate_def [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (V : Matrix n n ℝ) (d : ι → ℝ) :
    lieStateUpdate B V d = V * lieExp B d :=
  rfl

@[simp]
theorem lieStateUpdate_zero [Fintype ι] [Fintype n] [DecidableEq n]
    (B : ι → Matrix n n ℝ) (V : Matrix n n ℝ) :
    lieStateUpdate B V 0 = V := by
  simp [lieStateUpdate_def]

end EstimationDerivatives

/-! ### 4. Pseudo-Inverse Tensor Derivative of $\Log$ -/

section LogPseudoInverse

variable {ι r c : Type*} [Fintype r] [Fintype c]

/-- The forward-derivative Gram matrix `P_{mn} = (∂D_{op}/∂d_m) (∂D_{op}/∂d_n)` formed by
contracting the forward derivative tensor `dExp : ι → Matrix r c ℝ` across its matrix dimensions. -/
def derivGramMatrix (dExp : ι → Matrix r c ℝ) : Matrix ι ι ℝ :=
  basisGramMatrix dExp

/-- Definitional unfolding of `derivGramMatrix`. -/
theorem derivGramMatrix_def (dExp : ι → Matrix r c ℝ) :
    derivGramMatrix dExp = basisGramMatrix dExp :=
  rfl

@[simp, grind =]
theorem derivGramMatrix_apply (dExp : ι → Matrix r c ℝ) (m n : ι) :
    derivGramMatrix dExp m n = ∑ o : r, ∑ p : c, dExp m o p * dExp n o p :=
  rfl

/-- The pseudo-inverse tensor `P(d)_{ikl} = (P⁻¹)_{ij} (∂D_{kl}/∂d_j)` representing the
least-squares derivative of `Log(D)_i` with respect to `D_{kl}`. -/
def logDerivPseudoInverse [Fintype ι] [DecidableEq ι]
    (dExp : ι → Matrix r c ℝ) (i : ι) (k : r) (l : c) : ℝ :=
  ∑ j : ι, (derivGramMatrix dExp)⁻¹ i j * dExp j k l

/-- Definitional unfolding of `logDerivPseudoInverse`. -/
theorem logDerivPseudoInverse_def [Fintype ι] [DecidableEq ι] (dExp : ι → Matrix r c ℝ) :
    logDerivPseudoInverse dExp =
      fun i k l ↦ ∑ j : ι, (derivGramMatrix dExp)⁻¹ i j * dExp j k l :=
  rfl

@[simp, grind =]
theorem logDerivPseudoInverse_apply [Fintype ι] [DecidableEq ι]
    (dExp : ι → Matrix r c ℝ) (i : ι) (k : r) (l : c) :
    logDerivPseudoInverse dExp i k l =
      ∑ j : ι, (derivGramMatrix dExp)⁻¹ i j * dExp j k l :=
  rfl

/-- Contracting `logDerivPseudoInverse dExp` with any matrix perturbation `ΔD : Matrix r c ℝ`
computes the least-squares subspace projection `tensorProject dExp ΔD`. -/
theorem sum_logDerivPseudoInverse_mul [Fintype ι] [DecidableEq ι]
    (dExp : ι → Matrix r c ℝ) (ΔD : Matrix r c ℝ) (i : ι) :
    (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l) =
      tensorProject dExp ΔD i := by
  calc (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l)
      = ∑ k : r, ∑ j : ι, ∑ l : c, (derivGramMatrix dExp)⁻¹ i j * dExp j k l * ΔD k l := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [logDerivPseudoInverse_apply, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ j : ι, ∑ k : r, ∑ l : c, (derivGramMatrix dExp)⁻¹ i j * dExp j k l * ΔD k l :=
        Finset.sum_comm
    _ = tensorProject dExp ΔD i := rfl

/-- At `d = 0`, where the forward derivative of `Exp` is the Lie algebra basis tensor `B`,
contracting `logDerivPseudoInverse B` with any matrix `M` recovers `lieVee B M`. -/
theorem sum_logDerivPseudoInverse_eq_lieVee [Fintype ι] [DecidableEq ι]
    {n : Type*} [Fintype n] (B : ι → Matrix n n ℝ) (M : Matrix n n ℝ) (i : ι) :
    (∑ k : n, ∑ l : n, logDerivPseudoInverse B i k l * M k l) = lieVee B M i :=
  sum_logDerivPseudoInverse_mul B M i

/-- Left-inverse identity on the tangent plane: when `derivGramMatrix dExp` is invertible,
contracting `logDerivPseudoInverse dExp` with `dExp` yields the identity matrix `δ_{ir}`. -/
theorem sum_logDerivPseudoInverse_mul_dExp [Fintype ι] [DecidableEq ι] {dExp : ι → Matrix r c ℝ}
    (hP : IsUnit (derivGramMatrix dExp)) (i j : ι) :
    (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * dExp j k l) =
      if i = j then 1 else 0 := by
  rw [sum_logDerivPseudoInverse_mul]
  have hsingle : dExp j = tensorSynthesize dExp (Pi.single j 1) := by
    rw [tensorSynthesize_single, one_smul]
  rw [hsingle, tensorProject_tensorSynthesize hP, Pi.single_apply]

/-- **Algebraic tangent-vector recovery of `logDerivPseudoInverse`.** When `derivGramMatrix dExp`
is invertible, contracting `logDerivPseudoInverse dExp` against any synthesized tangent vector
`tensorSynthesize dExp δ` recovers the coordinate vector `δ` identically:
`∑ k, ∑ l, logDerivPseudoInverse dExp i k l * (tensorSynthesize dExp δ) k l = δ i`.
The analytic chain-rule consequences for a local logarithm `Log` are proved below. -/
theorem logDerivPseudoInverse_tangent_consistency [Fintype ι] [DecidableEq ι]
    {dExp : ι → Matrix r c ℝ} (hP : IsUnit (derivGramMatrix dExp)) (δ : ι → ℝ) (i : ι) :
    (∑ k : r, ∑ l : c,
      logDerivPseudoInverse dExp i k l * (tensorSynthesize dExp δ) k l) = δ i := by
  rw [sum_logDerivPseudoInverse_mul, tensorProject_tensorSynthesize hP]

/-- **Vectorized Moore–Penrose pseudoinverse equivalence for `logDerivPseudoInverse`.** When
`dExp : ι → Matrix r c ℝ` is linearly independent over `ℝ`, contracting
`logDerivPseudoInverse dExp` with any matrix perturbation `ΔD` equals applying the Moore–Penrose
pseudoinverse `(basisVecMatrix dExp).pinv` to the vectorized matrix `vecOfMatrix ΔD`. -/
theorem logDerivPseudoInverse_eq_pinv_mulVec [Fintype ι] [DecidableEq ι]
    {dExp : ι → Matrix r c ℝ} (hdExp : LinearIndependent ℝ dExp) (ΔD : Matrix r c ℝ) :
    (fun i ↦ ∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l) =
      (basisVecMatrix dExp).pinv *ᵥ vecOfMatrix ΔD := by
  rw [← tensorProject_eq_pinv_mulVec hdExp ΔD]
  ext i
  exact sum_logDerivPseudoInverse_mul dExp ΔD i

/-- **Least-squares projection optimality of `logDerivPseudoInverse`.** When `derivGramMatrix dExp`
is invertible, for any ambient matrix perturbation `ΔD : Matrix r c ℝ` (not necessarily tangent to
the Lie group manifold), the vector `v*_i = ∑ k, ∑ l, logDerivPseudoInverse dExp i k l * ΔD_{kl}`
minimizes the squared Frobenius distance `subspaceLeastSquaresObj dExp ΔD v` to the tangent plane
spanned by `dExp`. -/
theorem subspaceLeastSquaresObj_logDerivPseudoInverse_le [Fintype ι] [DecidableEq ι]
    {dExp : ι → Matrix r c ℝ}
    (hP : IsUnit (derivGramMatrix dExp)) (ΔD : Matrix r c ℝ) (v : ι → ℝ) :
    subspaceLeastSquaresObj dExp ΔD
      (fun i ↦ ∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l) ≤
      subspaceLeastSquaresObj dExp ΔD v := by
  have heq :
      (fun i ↦ ∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l) =
        tensorProject dExp ΔD := by
    ext i
    exact sum_logDerivPseudoInverse_mul dExp ΔD i
  rw [heq]
  exact subspaceLeastSquaresObj_tensorProject_le hP ΔD v

/-- **Analytic Fréchet chain rule for `Log` on the tangent plane.** If `Exp` has Fréchet derivative
`tensorSynthesizeLinear dExp` at `d`, `derivGramMatrix dExp` is invertible, `Log (Exp v) = v` near
`d`, and `Log` has Fréchet derivative `dLog` at `Exp d`, then on every tangent matrix
`ΔD ∈ Submodule.span ℝ (Set.range dExp)`, `dLog ΔD i` agrees identically with the pseudo-inverse
tensor contraction `∑ k, ∑ l, logDerivPseudoInverse dExp i k l * ΔD k l`. -/
theorem fderiv_log_eq_logDerivPseudoInverse_on_tangent [Fintype ι] [DecidableEq ι]
    {Exp : (ι → ℝ) → Matrix r c ℝ} {Log : Matrix r c ℝ → (ι → ℝ)}
    {dExp : ι → Matrix r c ℝ} {dLog : Matrix r c ℝ →L[ℝ] (ι → ℝ)} {d : ι → ℝ}
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp))
    (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hLog : HasFDerivAt Log dLog (Exp d))
    {ΔD : Matrix r c ℝ} (hΔD : ΔD ∈ Submodule.span ℝ (Set.range dExp)) (i : ι) :
    dLog ΔD i = ∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * ΔD k l := by
  have hcomp :
      HasFDerivAt (Log ∘ Exp) (dLog.comp (tensorSynthesizeLinear dExp).toContinuousLinearMap) d :=
    hLog.comp d hExp
  have hid : HasFDerivAt (Log ∘ Exp) (ContinuousLinearMap.id ℝ (ι → ℝ)) d :=
    (hasFDerivAt_id d).congr_of_eventuallyEq hLogExp
  have hleft :
      dLog.comp (tensorSynthesizeLinear dExp).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (ι → ℝ) :=
    hcomp.unique hid
  rw [← range_tensorSynthesizeLinear] at hΔD
  rcases hΔD with ⟨δ, rfl⟩
  have hval : dLog (tensorSynthesizeLinear dExp δ) = δ := by
    have h := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ L δ) hleft
    simpa only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.id_apply] using h
  rw [hval, tensorSynthesizeLinear_apply, logDerivPseudoInverse_tangent_consistency hP δ i]

/-- **Analytic curve chain rule for `Log` without off-manifold differentiability.** If `Exp` has
Fréchet derivative `tensorSynthesizeLinear dExp` at `d`, `derivGramMatrix dExp` is invertible,
`Log (Exp v) = v` near `d`, and a matrix curve `F` agrees near `0` with `Exp ∘ γ` for a
differentiable parameter curve `γ` with `γ 0 = d` and derivative `γ'` at `0`, then
`t ↦ Log (F t) i` has derivative
`∑ k, ∑ l, logDerivPseudoInverse dExp i k l * deriv F 0 k l` at `0`. -/
theorem hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse [Fintype ι] [DecidableEq ι]
    {Exp : (ι → ℝ) → Matrix r c ℝ} {Log : Matrix r c ℝ → (ι → ℝ)}
    {dExp : ι → Matrix r c ℝ} {d : ι → ℝ}
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp))
    (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    {F : ℝ → Matrix r c ℝ} {γ : ℝ → (ι → ℝ)} {γ' : ι → ℝ}
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0)
    (hF : ∀ᶠ t in nhds (0 : ℝ), F t = Exp (γ t)) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ Log (F t) i)
      (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * deriv F 0 k l) 0 := by
  have hFderiv : HasDerivAt F (tensorSynthesize dExp γ') 0 := by
    have hExpγ : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap (γ 0) :=
      hγ0.symm ▸ hExp
    have hcomp : HasDerivAt (fun t : ℝ ↦ Exp (γ t)) (tensorSynthesize dExp γ') 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        LinearMap.coe_toContinuousLinearMap', tensorSynthesizeLinear_apply] using
        (hExpγ.comp (0 : ℝ) hγ.hasFDerivAt).hasDerivAt
    exact hcomp.congr_of_eventuallyEq hF
  have htend : Filter.Tendsto γ (nhds (0 : ℝ)) (nhds d) := hγ0 ▸ hγ.continuousAt.tendsto
  have hLogF : ∀ᶠ t in nhds (0 : ℝ), Log (F t) i = γ t i := by
    filter_upwards [hF, htend.eventually hLogExp] with t ht hlt
    rw [ht, hlt]
  have hγi : HasDerivAt (fun t : ℝ ↦ γ t i) (γ' i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hγ
  have hderiv : HasDerivAt (fun t : ℝ ↦ Log (F t) i) (γ' i) 0 :=
    hγi.congr_of_eventuallyEq hLogF
  have hsum :
      (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * deriv F 0 k l) = γ' i := by
    have hder : ∀ k l, deriv F 0 k l = tensorSynthesize dExp γ' k l := fun k l ↦
      congrFun (congrFun hFderiv.deriv k) l
    simp only [hder]
    exact logDerivPseudoInverse_tangent_consistency hP γ' i
  rwa [hsum]

/-- Explicit-derivative form of `hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse`: when `F`
satisfies `HasDerivAt F F' 0` in addition to matching `Exp ∘ γ` near `0`, `t ↦ Log (F t) i` has
derivative `∑ k, ∑ l, logDerivPseudoInverse dExp i k l * F' k l` at `0`. -/
theorem hasDerivAt_log_comp_curve_of_hasDerivAt [Fintype ι] [DecidableEq ι]
    {Exp : (ι → ℝ) → Matrix r c ℝ} {Log : Matrix r c ℝ → (ι → ℝ)}
    {dExp : ι → Matrix r c ℝ} {d : ι → ℝ}
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp))
    (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    {F : ℝ → Matrix r c ℝ} {F' : Matrix r c ℝ} {γ : ℝ → (ι → ℝ)} {γ' : ι → ℝ}
    (hγ0 : γ 0 = d) (hγ : HasDerivAt γ γ' 0)
    (hF : ∀ᶠ t in nhds (0 : ℝ), F t = Exp (γ t))
    (hF' : HasDerivAt F F' 0) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ Log (F t) i)
      (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * F' k l) 0 := by
  have hder : ∀ k l, deriv F 0 k l = F' k l := fun k l ↦ congrFun (congrFun hF'.deriv k) l
  simpa only [hder] using
    hasDerivAt_log_comp_curve_eq_logDerivPseudoInverse hExp hP hLogExp hγ0 hγ hF i

/-- **Analytic curve chain rule for `Log` along any curve with tangent velocity.** If `Exp` has
Fréchet derivative `tensorSynthesizeLinear dExp` at `d`, `derivGramMatrix dExp` is invertible,
`Log (Exp v) = v` near `d`, `Log` has Fréchet derivative `dLog` at `Exp d`, and `F` is a matrix
curve with `F 0 = Exp d` and tangent derivative `F' ∈ Submodule.span ℝ (Set.range dExp)` at `0`,
then `t ↦ Log (F t) i` has derivative
`∑ k, ∑ l, logDerivPseudoInverse dExp i k l * F' k l` at `0`. -/
theorem hasDerivAt_log_comp_of_tangent_deriv [Fintype ι] [DecidableEq ι]
    {Exp : (ι → ℝ) → Matrix r c ℝ} {Log : Matrix r c ℝ → (ι → ℝ)}
    {dExp : ι → Matrix r c ℝ} {dLog : Matrix r c ℝ →L[ℝ] (ι → ℝ)} {d : ι → ℝ}
    (hExp : HasFDerivAt Exp (tensorSynthesizeLinear dExp).toContinuousLinearMap d)
    (hP : IsUnit (derivGramMatrix dExp))
    (hLogExp : ∀ᶠ v in nhds d, Log (Exp v) = v)
    (hLog : HasFDerivAt Log dLog (Exp d))
    {F : ℝ → Matrix r c ℝ} {F' : Matrix r c ℝ}
    (hF0 : F 0 = Exp d) (hF : HasDerivAt F F' 0)
    (hF'_mem : F' ∈ Submodule.span ℝ (Set.range dExp)) (i : ι) :
    HasDerivAt (fun t : ℝ ↦ Log (F t) i)
      (∑ k : r, ∑ l : c, logDerivPseudoInverse dExp i k l * F' k l) 0 := by
  have hLog' : HasFDerivAt Log dLog (F 0) := hF0.symm ▸ hLog
  have hcomp : HasDerivAt (fun t : ℝ ↦ Log (F t)) (dLog F') 0 := hLog'.comp_hasDerivAt (0 : ℝ) hF
  have hi : HasDerivAt (fun t : ℝ ↦ Log (F t) i) (dLog F' i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hcomp
  rwa [fderiv_log_eq_logDerivPseudoInverse_on_tangent hExp hP hLogExp hLog hF'_mem i] at hi

end LogPseudoInverse

end Papers.arxiv_2606_10289
