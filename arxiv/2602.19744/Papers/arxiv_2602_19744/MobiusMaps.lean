module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "Invariant measures for
   piecewise fractional linear maps", arXiv:2602.19744 (v1), https://arxiv.org/abs/2602.19744.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Fractional Linear Maps, Adjoint Duals, and Invariant Densities on $[0, 1]$

Foundational definitions and theorems for piecewise fractional linear (Möbius) maps on the unit
interval $B = [0, 1]$ following Section 0 of Fritz Schweiger, *Invariant measures for piecewise
fractional linear maps* (`arXiv:2602.19744v1`).

## Main declarations

- `Papers.«arxiv-2602.19744».mobiusEval`, `Papers.«arxiv-2602.19744».mobiusJacobian`:
  fractional linear map $V_M(x) = (c + d x)/(a + b x)$ and Jacobian
  $\omega_M(x) = \lvert a d - b c \rvert / (a + b x)^2$ associated to
  $M = \bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)$.
- `Papers.«arxiv-2602.19744».mobiusEval_mul`, `Papers.«arxiv-2602.19744».hasDerivAt_mobiusEval`,
  `Papers.«arxiv-2602.19744».mobiusJacobian_mul`: matrix composition homomorphism, derivative,
  and Jacobian cocycle.
- `Papers.«arxiv-2602.19744».symmMobiusMat`, `Papers.«arxiv-2602.19744».HasNaturalDualMat`,
  `Papers.«arxiv-2602.19744».mobiusEval_symmMobiusMat_comp`: natural dual conjugation
  $\psi \circ V_M = V_M^* \circ \psi$ for $\psi(t) = (B + D t)/(A + B t)$ and $M^* = M^T$.
- `Papers.«arxiv-2602.19744».dualIntervalDensity`,
  `Papers.«arxiv-2602.19744».intervalIntegral_dualKernel_eq`,
  `Papers.«arxiv-2602.19744».singularDualDensity`: invariant densities associated to natural,
  exceptional, and singular dual intervals $B^* = [\eta, \theta]$ or $B^* = \{\xi\}$.
- `Papers.«arxiv-2602.19744».kuzmin_naturalDual_threeBranch`,
  `Papers.«arxiv-2602.19744».kuzmin_singularDual_threeBranch`,
  `Papers.«arxiv-2602.19744».measurePreserving_of_kuzmin_threeBranch`: Kuzmin transfer equation
  and invariant measure construction via `MeasureTheory.Measure.withDensity`.
- `Papers.«arxiv-2602.19744».oneStepExtensionMap`,
  `Papers.«arxiv-2602.19744».oneStepExtensionDensity`,
  `Papers.«arxiv-2602.19744».kuzmin_oneStepExtension`,
  `Papers.«arxiv-2602.19744».measurePreserving_oneStepExtension`: three-branch $1$-step extension
  map and its non-rational infinite-pole invariant density.

## Source correspondence

- `InvariantMeasures.tex` (Section 0, lines 42–71):
  inverse branch formula $V_j(x) = (c_j + d_j x)/(a_j + b_j x)$, Jacobian $\omega_j(x)$,
  adjoint matrix $V_j^*$, natural/singular dual conjugation $\psi(t) = (B + D t)/(A + B t)$,
  integral density formula $h(x) = \int_{B^*} (1 + x y)^{-2}\, dy$, and $1$-step extension.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19744

open MeasureTheory Set Filter
open scoped Topology Interval Matrix

section MatrixAction

variable {K : Type*} [Field K]

/-- Fractional linear map $V_M(x) = (c + d x) / (a + b x)$ associated to the $2 \times 2$ matrix
$M = \bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)$, matching Schweiger's
convention where row $0$ holds the denominator coefficients $(a, b)$ and row $1$ holds the
numerator coefficients $(c, d)$. -/
def mobiusEval (M : Matrix (Fin 2) (Fin 2) K) (x : K) : K :=
  (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x)

lemma mobiusEval_def (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    mobiusEval M x = (M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x) := rfl

@[simp]
lemma mobiusEval_zero (M : Matrix (Fin 2) (Fin 2) K) :
    mobiusEval M 0 = M 1 0 / M 0 0 := by
  simp [mobiusEval_def]

@[simp]
lemma mobiusEval_one (M : Matrix (Fin 2) (Fin 2) K) :
    mobiusEval M 1 = (M 1 0 + M 1 1) / (M 0 0 + M 0 1) := by
  simp [mobiusEval_def]

/-- Matrix multiplication acts as function composition for `mobiusEval` whenever the intermediate
and composite denominators are nonzero. -/
theorem mobiusEval_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) K) (x : K)
    (h₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0)
    (h₁ : M₁ 0 0 + M₁ 0 1 * mobiusEval M₂ x ≠ 0) :
    mobiusEval (M₁ * M₂) x = mobiusEval M₁ (mobiusEval M₂ x) := by
  have h₁₂ : (M₁ * M₂) 0 0 + (M₁ * M₂) 0 1 * x ≠ 0 := by
    intro hzero
    apply h₁
    simp only [mobiusEval_def]
    rw [mul_div, add_div' _ _ _ h₂, div_eq_zero_iff]
    left
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hzero
    linear_combination hzero
  simp only [mobiusEval_def, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₁₂ ⊢
  field_simp [h₂, h₁, h₁₂]
  ring

/-- Symmetric $2 \times 2$ matrix $\Psi(A, B, D) = \bigl(\begin{smallmatrix} A & B \\ B & D
\end{smallmatrix}\bigr)$ representing the self-adjoint conjugation map
$\psi(t) = (B + D t)/(A + B t)$. -/
def symmMobiusMat (A B D : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => A
    | 0, 1 => B
    | 1, 0 => B
    | 1, 1 => D

omit [Field K] in
@[simp]
lemma symmMobiusMat_transpose (A B D : K) :
    (symmMobiusMat A B D)ᵀ = symmMobiusMat A B D := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mobiusEval_symmMobiusMat (A B D t : K) :
    mobiusEval (symmMobiusMat A B D) t = (B + D * t) / (A + B * t) := rfl

/-- Natural dual matrix relation $\Psi(A, B, D) M = M^T \Psi(A, B, D)$, encoding the projective
commutation $\psi \circ V_M = V_M^* \circ \psi$ with the adjoint branch $V_M^* = V_{M^T}$. -/
def HasNaturalDualMat (M : Matrix (Fin 2) (Fin 2) K) (A B D : K) : Prop :=
  symmMobiusMat A B D * M = Mᵀ * symmMobiusMat A B D

/-- `HasNaturalDualMat M A B D` holds if and only if the single off-diagonal symmetry equation
$A b + B d = B a + D c$ holds for
$M = \bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)$. -/
theorem hasNaturalDualMat_iff (M : Matrix (Fin 2) (Fin 2) K) (A B D : K) :
    HasNaturalDualMat M A B D ↔
      A * M 0 1 + B * M 1 1 = B * M 0 0 + D * M 1 0 := by
  unfold HasNaturalDualMat
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [symmMobiusMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination h01
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [symmMobiusMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply] <;> dsimp
    · ring
    · linear_combination h
    · linear_combination -h
    · ring

/-- When `HasNaturalDualMat M A B D` holds, the fractional linear map
$\psi(t) = (B + D t)/(A + B t)$ intertwines $V_M$ and its adjoint $V_{M^T}$:
$\psi(V_M(x)) = V_{M^T}(\psi(x))$. -/
theorem mobiusEval_symmMobiusMat_comp {M : Matrix (Fin 2) (Fin 2) K} {A B D x : K}
    (hdual : HasNaturalDualMat M A B D)
    (hx : M 0 0 + M 0 1 * x ≠ 0)
    (hψ₁ : A + B * mobiusEval M x ≠ 0)
    (hψ₂ : A + B * x ≠ 0)
    (hadj : Mᵀ 0 0 + Mᵀ 0 1 * mobiusEval (symmMobiusMat A B D) x ≠ 0) :
    mobiusEval (symmMobiusMat A B D) (mobiusEval M x) =
      mobiusEval Mᵀ (mobiusEval (symmMobiusMat A B D) x) := by
  rw [← mobiusEval_mul (symmMobiusMat A B D) M x hx hψ₁, hdual,
    mobiusEval_mul Mᵀ (symmMobiusMat A B D) x hψ₂ hadj]

end MatrixAction

section RealAnalytics

/-- Jacobian $\omega_M(x) = \lvert a d - b c \rvert / (a + b x)^2$ of a real fractional linear
branch $V_M(x) = (c + d x)/(a + b x)$. -/
noncomputable def mobiusJacobian (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  |M.det| / (M 0 0 + M 0 1 * x) ^ 2

lemma mobiusJacobian_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobiusJacobian M x = |M.det| / (M 0 0 + M 0 1 * x) ^ 2 := rfl

lemma mobiusJacobian_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    0 ≤ mobiusJacobian M x :=
  div_nonneg (abs_nonneg _) (sq_nonneg _)

/-- Derivative of `mobiusEval M` at any point `x` where the denominator $a + b x$ is nonzero:
$\frac{d}{dx} \frac{c + d x}{a + b x} = \frac{a d - b c}{(a + b x)^2}$. -/
theorem hasDerivAt_mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    (hx : M 0 0 + M 0 1 * x ≠ 0) :
    HasDerivAt (mobiusEval M) (M.det / (M 0 0 + M 0 1 * x) ^ 2) x := by
  have hnum : HasDerivAt (fun t ↦ M 1 0 + M 1 1 * t) (M 1 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (M 1 1)).const_add (M 1 0)
  have hden : HasDerivAt (fun t ↦ M 0 0 + M 0 1 * t) (M 0 1) x := by
    simpa using ((hasDerivAt_id x).const_mul (M 0 1)).const_add (M 0 0)
  have hdiv : HasDerivAt (mobiusEval M)
      ((M 1 1 * (M 0 0 + M 0 1 * x) - (M 1 0 + M 1 1 * x) * M 0 1) /
        (M 0 0 + M 0 1 * x) ^ 2) x := hnum.div hden hx
  convert hdiv using 1
  rw [Matrix.det_fin_two]
  ring

/-- Jacobian chain rule: $\omega_{M_1 M_2}(x) = \omega_{M_1}(V_{M_2}(x)) \omega_{M_2}(x)$. -/
theorem mobiusJacobian_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    (h₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0) :
    mobiusJacobian (M₁ * M₂) x =
      mobiusJacobian M₁ (mobiusEval M₂ x) * mobiusJacobian M₂ x := by
  simp only [mobiusJacobian_def, mobiusEval_def, Matrix.det_mul, abs_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  have hden : M₁ 0 0 * M₂ 0 0 + M₁ 0 1 * M₂ 1 0 +
      (M₁ 0 0 * M₂ 0 1 + M₁ 0 1 * M₂ 1 1) * x =
      (M₁ 0 0 + M₁ 0 1 * ((M₂ 1 0 + M₂ 1 1 * x) / (M₂ 0 0 + M₂ 0 1 * x))) *
        (M₂ 0 0 + M₂ 0 1 * x) := by
    field_simp [h₂]
    ring
  rw [hden, mul_pow]
  by_cases h₁ : M₁ 0 0 + M₁ 0 1 * ((M₂ 1 0 + M₂ 1 1 * x) / (M₂ 0 0 + M₂ 0 1 * x)) = 0
  · rw [h₁]; ring
  · field_simp [h₁, h₂]

private lemma affine_pos_on_Icc {a b x : ℝ} (h0 : 0 < a) (h1 : 0 < a + b) (hx : x ∈ Icc 0 1) :
    0 < a + b * x := by
  have heq : a + b * x = (1 - x) * a + x * (a + b) := by ring
  rw [heq]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · linarith
    · exact add_pos (mul_pos (sub_pos.mpr hx1) h0) (mul_pos hx0 h1)

/-- Strict monotonicity of `mobiusEval M` on `[0, 1]` when $\det M > 0$ and the denominator is
strictly positive at both endpoints $0$ and $1$. -/
theorem strictMonoOn_mobiusEval_Icc (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : 0 < M.det) (h0 : 0 < M 0 0) (h1 : 0 < M 0 0 + M 0 1) :
    StrictMonoOn (mobiusEval M) (Icc 0 1) := by
  intro x hx y hy hxy
  have hdenx : 0 < M 0 0 + M 0 1 * x := affine_pos_on_Icc h0 h1 hx
  have hdeny : 0 < M 0 0 + M 0 1 * y := affine_pos_on_Icc h0 h1 hy
  simp only [mobiusEval_def]
  rw [div_lt_div_iff₀ hdenx hdeny]
  have hdiff : (M 1 0 + M 1 1 * y) * (M 0 0 + M 0 1 * x) -
      (M 1 0 + M 1 1 * x) * (M 0 0 + M 0 1 * y) = M.det * (y - x) := by
    simp only [Matrix.det_fin_two]
    ring
  nlinarith [sub_pos.mpr hxy]

/-- Strict antitonicity of `mobiusEval M` on `[0, 1]` when $\det M < 0$ and the denominator is
strictly positive at both endpoints $0$ and $1$. -/
theorem strictAntiOn_mobiusEval_Icc (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det < 0) (h0 : 0 < M 0 0) (h1 : 0 < M 0 0 + M 0 1) :
    StrictAntiOn (mobiusEval M) (Icc 0 1) := by
  intro x hx y hy hxy
  have hdenx : 0 < M 0 0 + M 0 1 * x := affine_pos_on_Icc h0 h1 hx
  have hdeny : 0 < M 0 0 + M 0 1 * y := affine_pos_on_Icc h0 h1 hy
  simp only [mobiusEval_def]
  rw [div_lt_div_iff₀ hdeny hdenx]
  have hdiff : (M 1 0 + M 1 1 * x) * (M 0 0 + M 0 1 * y) -
      (M 1 0 + M 1 1 * y) * (M 0 0 + M 0 1 * x) = (-M.det) * (y - x) := by
    simp only [Matrix.det_fin_two]
    ring
  nlinarith [sub_pos.mpr hxy]

/-- Invariant density $h(x) = \theta / (1 + \theta x) - \eta / (1 + \eta x)$ associated to a
dual interval $B^* = [\eta, \theta]$. -/
noncomputable def dualIntervalDensity (η θ x : ℝ) : ℝ :=
  θ / (1 + θ * x) - η / (1 + η * x)

lemma dualIntervalDensity_def (η θ x : ℝ) :
    dualIntervalDensity η θ x = θ / (1 + θ * x) - η / (1 + η * x) := rfl

lemma dualIntervalDensity_eq_sub_div (η θ x : ℝ)
    (hη : 1 + η * x ≠ 0) (hθ : 1 + θ * x ≠ 0) :
    dualIntervalDensity η θ x = (θ - η) / ((1 + θ * x) * (1 + η * x)) := by
  rw [dualIntervalDensity_def, div_sub_div _ _ hθ hη]
  congr 1; ring

/-- Integral formula for the invariant density on $B^* = [\eta, \theta]$:
$\int_\eta^\theta (1 + x y)^{-2}\, dy = \theta / (1 + \theta x) - \eta / (1 + \eta x)$. -/
theorem intervalIntegral_dualKernel_eq {η θ x : ℝ} (hηθ : η ≤ θ)
    (hpos : ∀ y ∈ Icc η θ, 0 < 1 + x * y) :
    ∫ y in η..θ, 1 / (1 + x * y) ^ 2 = dualIntervalDensity η θ x := by
  have h1η : 1 + η * x ≠ 0 := by
    have := hpos η ⟨le_rfl, hηθ⟩
    linarith
  have h1θ : 1 + θ * x ≠ 0 := by
    have := hpos θ ⟨hηθ, le_rfl⟩
    linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp [dualIntervalDensity_def]
  · set F : ℝ → ℝ := fun y ↦ y / (1 + x * y)
    have hderiv : ∀ y ∈ uIcc η θ, HasDerivAt F (1 / (1 + x * y) ^ 2) y := by
      intro y hy
      rw [uIcc_of_le hηθ] at hy
      have hne : 1 + x * y ≠ 0 := ne_of_gt (hpos y hy)
      have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
      have hden : HasDerivAt (fun t : ℝ ↦ 1 + x * t) x y := by
        simpa using ((hasDerivAt_id y).const_mul x).const_add 1
      convert hnum.div hden hne using 1
      ring
    have hint : IntervalIntegrable (fun y ↦ 1 / (1 + x * y) ^ 2) volume η θ := by
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le hηθ] at hy
      have hne : 1 + x * y ≠ 0 := ne_of_gt (hpos y hy)
      fun_prop (disch := exact pow_ne_zero 2 hne)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, dualIntervalDensity_def]
    have e1 : 1 + x * θ = 1 + θ * x := by ring
    have e2 : 1 + x * η = 1 + η * x := by ring
    rw [e1, e2]

/-- Singular dual invariant density $h(x) = 1 / (1 + \xi x)^2$ when $B^* = \{\xi\}$ shrinks to a
single common fixed point $\xi$ of the adjoint branches. -/
noncomputable def singularDualDensity (ξ x : ℝ) : ℝ :=
  1 / (1 + ξ * x) ^ 2

lemma singularDualDensity_def (ξ x : ℝ) :
    singularDualDensity ξ x = 1 / (1 + ξ * x) ^ 2 := rfl

private lemma one_add_mobiusEval_transpose_mul (M : Matrix (Fin 2) (Fin 2) ℝ)
    {y y' x : ℝ} (hy_eq : mobiusEval Mᵀ y = y')
    (hdenM : M 0 0 + M 0 1 * x ≠ 0) (hdeny : M 0 0 + M 1 0 * y ≠ 0) :
    1 + y' * x = ((M 0 0 + M 0 1 * x) * (1 + y * mobiusEval M x)) / (M 0 0 + M 1 0 * y) := by
  apply eq_div_of_mul_eq hdeny
  rw [← hy_eq]
  simp only [mobiusEval_def, Matrix.transpose_apply]
  have h1 : (1 + (M 0 1 + M 1 1 * y) / (M 0 0 + M 1 0 * y) * x) * (M 0 0 + M 1 0 * y) =
      (M 0 0 + M 1 0 * y) + (M 0 1 + M 1 1 * y) * x := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hdeny]
  have h2 : (M 0 0 + M 0 1 * x) * (1 + y * ((M 1 0 + M 1 1 * x) / (M 0 0 + M 0 1 * x))) =
      (M 0 0 + M 0 1 * x) + y * (M 1 0 + M 1 1 * x) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (M 0 0 + M 0 1 * x) y, mul_assoc,
      mul_div_cancel₀ _ hdenM]
  rw [h1, h2]
  ring

/-- Single-branch transformation identity for `dualIntervalDensity`: if $V_{M^T}(\eta) = \eta'$
and $V_{M^T}(\theta) = \theta'$, then
$\mathrm{dualIntervalDensity}\ \eta\ \theta\ (V_M(x)) \cdot \omega_M(x) =
\mathrm{sign}(\det M) \cdot \mathrm{dualIntervalDensity}\ \eta'\ \theta'\ x$. -/
theorem dualIntervalDensity_comp_mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ)
    {η η' θ θ' x : ℝ}
    (hη_eq : mobiusEval Mᵀ η = η') (hθ_eq : mobiusEval Mᵀ θ = θ')
    (hdenM : M 0 0 + M 0 1 * x ≠ 0)
    (hdenη : M 0 0 + M 1 0 * η ≠ 0) (hdenθ : M 0 0 + M 1 0 * θ ≠ 0)
    (h1η : 1 + η * mobiusEval M x ≠ 0) (h1θ : 1 + θ * mobiusEval M x ≠ 0) :
    dualIntervalDensity η θ (mobiusEval M x) * mobiusJacobian M x =
      (if 0 ≤ M.det then 1 else -1) * dualIntervalDensity η' θ' x := by
  have h1η' := one_add_mobiusEval_transpose_mul M hη_eq hdenM hdenη
  have h1θ' := one_add_mobiusEval_transpose_mul M hθ_eq hdenM hdenθ
  have hθ'_sub_η' : θ' - η' =
      M.det * (θ - η) / ((M 0 0 + M 1 0 * θ) * (M 0 0 + M 1 0 * η)) := by
    rw [← hθ_eq, ← hη_eq]
    simp only [mobiusEval_def, Matrix.transpose_apply, Matrix.det_fin_two]
    rw [div_sub_div _ _ hdenθ hdenη]
    congr 1; ring
  have h1η'_ne : 1 + η' * x ≠ 0 := by
    rw [h1η']
    exact div_ne_zero (mul_ne_zero hdenM h1η) hdenη
  have h1θ'_ne : 1 + θ' * x ≠ 0 := by
    rw [h1θ']
    exact div_ne_zero (mul_ne_zero hdenM h1θ) hdenθ
  rw [dualIntervalDensity_eq_sub_div η θ (mobiusEval M x) h1η h1θ,
    dualIntervalDensity_eq_sub_div η' θ' x h1η'_ne h1θ'_ne, mobiusJacobian_def,
    hθ'_sub_η', h1θ', h1η', div_mul_div_comm, div_mul_div_comm]
  have hd_prod : (M 0 0 + M 1 0 * θ) * (M 0 0 + M 1 0 * η) ≠ 0 :=
    mul_ne_zero hdenθ hdenη
  rw [div_div_div_cancel_right₀ hd_prod]
  split_ifs with hdet
  · rw [abs_of_nonneg hdet, one_mul]
    congr 1 <;> ring
  · rw [abs_of_neg (lt_of_not_ge hdet), neg_one_mul, ← neg_div]
    congr 1 <;> ring

/-- Single-branch transformation identity for `singularDualDensity`: if $\xi' = V_{M^T}(\xi)$
is the adjoint image of $\xi$, then
$\mathrm{singularDualDensity}\ \xi\ (V_M(x)) \cdot \omega_M(x) =
\frac{\lvert \det M \rvert}{(a + c \xi)^2} \, \mathrm{singularDualDensity}\ \xi'\ x$. -/
theorem singularDualDensity_comp_mobiusEval (M : Matrix (Fin 2) (Fin 2) ℝ)
    {ξ ξ' x : ℝ} (hξ_eq : mobiusEval Mᵀ ξ = ξ')
    (hdenM : M 0 0 + M 0 1 * x ≠ 0) (hdenξ : M 0 0 + M 1 0 * ξ ≠ 0) :
    singularDualDensity ξ (mobiusEval M x) * mobiusJacobian M x =
      (|M.det| / (M 0 0 + M 1 0 * ξ) ^ 2) * singularDualDensity ξ' x := by
  have h1ξ' := one_add_mobiusEval_transpose_mul M hξ_eq hdenM hdenξ
  simp only [singularDualDensity_def, mobiusJacobian_def, h1ξ', div_pow, mul_pow]
  rw [one_div_div, div_mul_div_comm, div_mul_div_comm,
    mul_comm (|M.det|) _, mul_div_mul_left _ _ (pow_ne_zero 2 hdenξ), one_mul]
  congr 1; ring

/-- Kuzmin's equation for a three-branch Möbius map with inverse branch matrices $M_1, M_2, M_3$
and a monotone dual partition $y_0, y_1, y_2, y_3$ of $[y_0, y_3]$ (or $[y_3, y_0]$)
under the adjoint branches $M_1^T, M_2^T, M_3^T$:
$\sum_{k=1}^3 \lvert \mathrm{dualIntervalDensity}\ y_0\ y_3\ (V_k(x)) \rvert \omega_k(x) =
\lvert \mathrm{dualIntervalDensity}\ y_0\ y_3\ x \rvert$. -/
theorem kuzmin_naturalDual_threeBranch (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ)
    {y₀ y₁ y₂ y₃ x : ℝ}
    (hmono : (y₀ ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ y₃) ∨ (y₃ ≤ y₂ ∧ y₂ ≤ y₁ ∧ y₁ ≤ y₀))
    (h1 : mobiusEval M₁ᵀ y₀ = y₀ ∧ mobiusEval M₁ᵀ y₃ = y₁ ∨
          mobiusEval M₁ᵀ y₀ = y₁ ∧ mobiusEval M₁ᵀ y₃ = y₀)
    (h2 : mobiusEval M₂ᵀ y₀ = y₁ ∧ mobiusEval M₂ᵀ y₃ = y₂ ∨
          mobiusEval M₂ᵀ y₀ = y₂ ∧ mobiusEval M₂ᵀ y₃ = y₁)
    (h3 : mobiusEval M₃ᵀ y₀ = y₂ ∧ mobiusEval M₃ᵀ y₃ = y₃ ∨
          mobiusEval M₃ᵀ y₀ = y₃ ∧ mobiusEval M₃ᵀ y₃ = y₂)
    (hdM₁ : M₁ 0 0 + M₁ 0 1 * x ≠ 0) (hdM₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0)
    (hdM₃ : M₃ 0 0 + M₃ 0 1 * x ≠ 0)
    (hd₁0 : M₁ 0 0 + M₁ 1 0 * y₀ ≠ 0) (hd₁3 : M₁ 0 0 + M₁ 1 0 * y₃ ≠ 0)
    (hd₂0 : M₂ 0 0 + M₂ 1 0 * y₀ ≠ 0) (hd₂3 : M₂ 0 0 + M₂ 1 0 * y₃ ≠ 0)
    (hd₃0 : M₃ 0 0 + M₃ 1 0 * y₀ ≠ 0) (hd₃3 : M₃ 0 0 + M₃ 1 0 * y₃ ≠ 0)
    (h1y₀ : 0 < 1 + y₀ * x) (h1y₁ : 0 < 1 + y₁ * x)
    (h1y₂ : 0 < 1 + y₂ * x) (h1y₃ : 0 < 1 + y₃ * x)
    (h1V₁0 : 1 + y₀ * mobiusEval M₁ x ≠ 0) (h1V₁3 : 1 + y₃ * mobiusEval M₁ x ≠ 0)
    (h1V₂0 : 1 + y₀ * mobiusEval M₂ x ≠ 0) (h1V₂3 : 1 + y₃ * mobiusEval M₂ x ≠ 0)
    (h1V₃0 : 1 + y₀ * mobiusEval M₃ x ≠ 0) (h1V₃3 : 1 + y₃ * mobiusEval M₃ x ≠ 0) :
    |dualIntervalDensity y₀ y₃ (mobiusEval M₁ x)| * mobiusJacobian M₁ x +
      |dualIntervalDensity y₀ y₃ (mobiusEval M₂ x)| * mobiusJacobian M₂ x +
      |dualIntervalDensity y₀ y₃ (mobiusEval M₃ x)| * mobiusJacobian M₃ x =
      |dualIntervalDensity y₀ y₃ x| := by
  have hbranch (M : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
      (hab : mobiusEval Mᵀ y₀ = a ∧ mobiusEval Mᵀ y₃ = b ∨
            mobiusEval Mᵀ y₀ = b ∧ mobiusEval Mᵀ y₃ = a)
      (hdM : M 0 0 + M 0 1 * x ≠ 0)
      (hdy₀ : M 0 0 + M 1 0 * y₀ ≠ 0) (hdy₃ : M 0 0 + M 1 0 * y₃ ≠ 0)
      (h1V0 : 1 + y₀ * mobiusEval M x ≠ 0) (h1V3 : 1 + y₃ * mobiusEval M x ≠ 0) :
      |dualIntervalDensity y₀ y₃ (mobiusEval M x)| * mobiusJacobian M x =
        |dualIntervalDensity a b x| := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h := dualIntervalDensity_comp_mobiusEval M ha hb hdM hdy₀ hdy₃ h1V0 h1V3
      rw [← abs_of_nonneg (mobiusJacobian_nonneg M x), ← abs_mul, h, abs_mul]
      split_ifs <;> simp
    · have h := dualIntervalDensity_comp_mobiusEval M hb ha hdM hdy₃ hdy₀ h1V3 h1V0
      have hflip : dualIntervalDensity y₀ y₃ (mobiusEval M x) =
          -dualIntervalDensity y₃ y₀ (mobiusEval M x) := by
        simp only [dualIntervalDensity_def]; ring
      rw [← abs_of_nonneg (mobiusJacobian_nonneg M x), ← abs_mul, hflip, neg_mul, abs_neg,
        h, abs_mul]
      split_ifs <;> simp
  have b1 := hbranch M₁ h1 hdM₁ hd₁0 hd₁3 h1V₁0 h1V₁3
  have b2 := hbranch M₂ h2 hdM₂ hd₂0 hd₂3 h1V₂0 h1V₂3
  have b3 := hbranch M₃ h3 hdM₃ hd₃0 hd₃3 h1V₃0 h1V₃3
  rw [b1, b2, b3]
  have hsum : dualIntervalDensity y₀ y₁ x + dualIntervalDensity y₁ y₂ x +
      dualIntervalDensity y₂ y₃ x = dualIntervalDensity y₀ y₃ x := by
    simp only [dualIntervalDensity_def]; ring
  have hd_nonneg {a b : ℝ} (hab : a ≤ b) (ha : 0 < 1 + a * x) (hb : 0 < 1 + b * x) :
      0 ≤ dualIntervalDensity a b x := by
    rw [dualIntervalDensity_eq_sub_div a b x (ne_of_gt ha) (ne_of_gt hb)]
    exact div_nonneg (sub_nonneg.mpr hab) (mul_nonneg (le_of_lt hb) (le_of_lt ha))
  have hd_nonpos {a b : ℝ} (hab : b ≤ a) (ha : 0 < 1 + a * x) (hb : 0 < 1 + b * x) :
      dualIntervalDensity a b x ≤ 0 := by
    rw [dualIntervalDensity_eq_sub_div a b x (ne_of_gt ha) (ne_of_gt hb)]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
      (mul_nonneg (le_of_lt hb) (le_of_lt ha))
  rcases hmono with ⟨h01, h12, h23⟩ | ⟨h32, h21, h10⟩
  · have d01 := hd_nonneg h01 h1y₀ h1y₁
    have d12 := hd_nonneg h12 h1y₁ h1y₂
    have d23 := hd_nonneg h23 h1y₂ h1y₃
    rw [abs_of_nonneg d01, abs_of_nonneg d12, abs_of_nonneg d23, abs_of_nonneg (by linarith), hsum]
  · have d01 := hd_nonpos h10 h1y₀ h1y₁
    have d12 := hd_nonpos h21 h1y₁ h1y₂
    have d23 := hd_nonpos h32 h1y₂ h1y₃
    rw [abs_of_nonpos d01, abs_of_nonpos d12, abs_of_nonpos d23, abs_of_nonpos (by linarith)]
    calc -dualIntervalDensity y₀ y₁ x + -dualIntervalDensity y₁ y₂ x +
          -dualIntervalDensity y₂ y₃ x =
        -(dualIntervalDensity y₀ y₁ x + dualIntervalDensity y₁ y₂ x +
          dualIntervalDensity y₂ y₃ x) := by ring
      _ = -dualIntervalDensity y₀ y₃ x := by rw [hsum]

/-- Kuzmin's equation for a three-branch Möbius map with singular dual density
$h(x) = 1 / (1 + \xi x)^2$ when $\xi$ is a common fixed point of the adjoint branches $M_k^T$
and $\sum_{k=1}^3 \lvert \det M_k \rvert / (a_k + c_k \xi)^2 = 1$. -/
theorem kuzmin_singularDual_threeBranch (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ)
    {ξ x : ℝ}
    (hf₁ : mobiusEval M₁ᵀ ξ = ξ) (hf₂ : mobiusEval M₂ᵀ ξ = ξ) (hf₃ : mobiusEval M₃ᵀ ξ = ξ)
    (hdM₁ : M₁ 0 0 + M₁ 0 1 * x ≠ 0) (hdM₂ : M₂ 0 0 + M₂ 0 1 * x ≠ 0)
    (hdM₃ : M₃ 0 0 + M₃ 0 1 * x ≠ 0)
    (hdξ₁ : M₁ 0 0 + M₁ 1 0 * ξ ≠ 0) (hdξ₂ : M₂ 0 0 + M₂ 1 0 * ξ ≠ 0)
    (hdξ₃ : M₃ 0 0 + M₃ 1 0 * ξ ≠ 0)
    (hsum : |M₁.det| / (M₁ 0 0 + M₁ 1 0 * ξ) ^ 2 +
            |M₂.det| / (M₂ 0 0 + M₂ 1 0 * ξ) ^ 2 +
            |M₃.det| / (M₃ 0 0 + M₃ 1 0 * ξ) ^ 2 = 1) :
    singularDualDensity ξ (mobiusEval M₁ x) * mobiusJacobian M₁ x +
      singularDualDensity ξ (mobiusEval M₂ x) * mobiusJacobian M₂ x +
      singularDualDensity ξ (mobiusEval M₃ x) * mobiusJacobian M₃ x =
      singularDualDensity ξ x := by
  rw [singularDualDensity_comp_mobiusEval M₁ hf₁ hdM₁ hdξ₁,
    singularDualDensity_comp_mobiusEval M₂ hf₂ hdM₂ hdξ₂,
    singularDualDensity_comp_mobiusEval M₃ hf₃ hdM₃ hdξ₃,
    ← add_mul, ← add_mul, hsum, one_mul]

/-- Measure invariance on $[0, 1]$ from Kuzmin's equation for a three-branch map $T : \mathbb{R}
\to \mathbb{R}$ with inverse branches $V_1, V_2, V_3$ partitioning $(0, 1)$ at $0 = p_0 < p_1 <
p_2 < p_3 = 1$: if $h \ge 0$ is measurable on $[0, 1]$ and satisfies
$\sum_{k=1}^3 h(V_k(x)) \omega_k(x) = h(x)$ for $x \in (0, 1)$, then
$\mu = \mathrm{volume.restrict}\ [0, 1]\mathrm{.withDensity}\ (\mathrm{ENNReal.ofReal} \circ h)$
is $T$-invariant (`MeasureTheory.MeasurePreserving T μ μ`). -/
theorem measurePreserving_of_kuzmin_threeBranch
    (T : ℝ → ℝ) (M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) ℝ) {p₁ p₂ : ℝ} (h : ℝ → ℝ)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hTmeas : Measurable T) (hhmeas : Measurable h) (hhnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hbranch₁ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x ∈ Ioo 0 p₁ ∧ T (mobiusEval M₁ x) = x)
    (hbranch₂ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₂ x ∈ Ioo p₁ p₂ ∧ T (mobiusEval M₂ x) = x)
    (hbranch₃ : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₃ x ∈ Ioo p₂ 1 ∧ T (mobiusEval M₃ x) = x)
    (hsurj₁ : ∀ y ∈ Ioo 0 p₁, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₁ x = y)
    (hsurj₂ : ∀ y ∈ Ioo p₁ p₂, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₂ x = y)
    (hsurj₃ : ∀ y ∈ Ioo p₂ 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M₃ x = y)
    (hden₁ : ∀ x ∈ Ioo (0 : ℝ) 1, M₁ 0 0 + M₁ 0 1 * x ≠ 0)
    (hden₂ : ∀ x ∈ Ioo (0 : ℝ) 1, M₂ 0 0 + M₂ 0 1 * x ≠ 0)
    (hden₃ : ∀ x ∈ Ioo (0 : ℝ) 1, M₃ 0 0 + M₃ 0 1 * x ≠ 0)
    (hkuzmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      h (mobiusEval M₁ x) * mobiusJacobian M₁ x +
        h (mobiusEval M₂ x) * mobiusJacobian M₂ x +
        h (mobiusEval M₃ x) * mobiusJacobian M₃ x = h x) :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (h x))
    MeasurePreserving T μ μ := by
  intro μ
  refine ⟨hTmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hTmeas hE]
  simp only [μ, withDensity_apply _ (hTmeas hE), withDensity_apply _ hE]
  have hsingle (M : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
      (hmap : ∀ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x ∈ Ioo a b ∧ T (mobiusEval M x) = x)
      (hsurj : ∀ y ∈ Ioo a b, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval M x = y)
      (hden : ∀ x ∈ Ioo (0 : ℝ) 1, M 0 0 + M 0 1 * x ≠ 0) :
      ∫⁻ y in (T ⁻¹' E) ∩ Ioo a b, ENNReal.ofReal (h y) =
        ∫⁻ x in E ∩ Ioo 0 1, ENNReal.ofReal (h (mobiusEval M x) * mobiusJacobian M x) := by
    have hinj : InjOn (mobiusEval M) (E ∩ Ioo 0 1) := by
      intro x hx y hy hxy
      have hx' := (hmap x hx.2).2
      have hy' := (hmap y hy.2).2
      rw [← hx', ← hy', hxy]
    have himg : mobiusEval M '' (E ∩ Ioo 0 1) = (T ⁻¹' E) ∩ Ioo a b := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, ⟨hxE, hx01⟩, rfl⟩
        exact ⟨(hmap x hx01).2.symm ▸ hxE, (hmap x hx01).1⟩
      · rintro ⟨hyTE, hyab⟩
        obtain ⟨x, hx01, rfl⟩ := hsurj y hyab
        exact ⟨x, ⟨(hmap x hx01).2 ▸ hyTE, hx01⟩, rfl⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hE.inter measurableSet_Ioo)
      (fun x hx ↦ (hasDerivAt_mobiusEval M x (hden x hx.2)).hasDerivWithinAt) hinj]
    refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
    have hV01 : mobiusEval M x ∈ Icc (0 : ℝ) 1 := by
      have hVab := (hmap x hx01).1
      exact ⟨by linarith [hVab.1, ha0], by linarith [hVab.2, hb1]⟩
    have hden_sq : 0 ≤ (M 0 0 + M 0 1 * x) ^ 2 := sq_nonneg _
    have hderiv_abs : |M.det / (M 0 0 + M 0 1 * x) ^ 2| = mobiusJacobian M x := by
      rw [mobiusJacobian_def, abs_div, abs_of_nonneg hden_sq]
    rw [hderiv_abs, ENNReal.ofReal_mul (hhnonneg _ hV01), mul_comm]
  have hsplit_lhs :
      ∫⁻ y in (T ⁻¹' E) ∩ Icc 0 1, ENNReal.ofReal (h y) =
        (∫⁻ y in (T ⁻¹' E) ∩ Ioo 0 p₁, ENNReal.ofReal (h y)) +
        (∫⁻ y in (T ⁻¹' E) ∩ Ioo p₁ p₂, ENNReal.ofReal (h y)) +
        (∫⁻ y in (T ⁻¹' E) ∩ Ioo p₂ 1, ENNReal.ofReal (h y)) := by
    have hae : ((T ⁻¹' E) ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (((T ⁻¹' E) ∩ Ioo 0 p₁) ∪ ((T ⁻¹' E) ∩ Ioo p₁ p₂)) ∪ ((T ⁻¹' E) ∩ Ioo p₂ 1) := by
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_)
        (measure_union_null
          (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton p₁))
          (measure_union_null (measure_singleton p₂) (measure_singleton (1 : ℝ))))
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_Icc, mem_Ioo,
        mem_singleton_iff] at hy ⊢
      by_contra! hne
      apply hy
      constructor
      · rintro ⟨hyE, h0, h1⟩
        rcases lt_trichotomy y p₁ with hlt1 | rfl | hgt1
        · left; left; exact ⟨hyE, lt_of_le_of_ne h0 (Ne.symm hne.1.1), hlt1⟩
        · exact False.elim (hne.1.2 rfl)
        · rcases lt_trichotomy y p₂ with hlt2 | rfl | hgt2
          · left; right; exact ⟨hyE, hgt1, hlt2⟩
          · exact False.elim (hne.2.1 rfl)
          · right; exact ⟨hyE, hgt2, lt_of_le_of_ne h1 hne.2.2⟩
      · rintro ((⟨hyE, h0, h1⟩ | ⟨hyE, h1, h2⟩) | ⟨hyE, h2, h1⟩)
        · exact ⟨hyE, le_of_lt h0, by linarith⟩
        · exact ⟨hyE, by linarith, by linarith⟩
        · exact ⟨hyE, by linarith, le_of_lt h1⟩
    have hres : volume.restrict ((T ⁻¹' E) ∩ Icc 0 1) =
        volume.restrict
          ((((T ⁻¹' E) ∩ Ioo 0 p₁) ∪ ((T ⁻¹' E) ∩ Ioo p₁ p₂)) ∪ ((T ⁻¹' E) ∩ Ioo p₂ 1)) :=
      Measure.restrict_congr_set hae
    rw [hres]
    have hdisj12 : Disjoint ((T ⁻¹' E) ∩ Ioo 0 p₁) ((T ⁻¹' E) ∩ Ioo p₁ p₂) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1)
    have hdisj123 : Disjoint (((T ⁻¹' E) ∩ Ioo 0 p₁) ∪ ((T ⁻¹' E) ∩ Ioo p₁ p₂))
        ((T ⁻¹' E) ∩ Ioo p₂ 1) := by
      refine disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_left.mpr fun _ h1 h3 ↦ not_lt_of_gt (lt_trans h1.2 hp₁₂) h3.1)
      · exact Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_left.mpr fun _ h2 h3 ↦ not_lt_of_gt h2.2 h3.1)
    rw [lintegral_union ((hTmeas hE).inter measurableSet_Ioo) hdisj123,
      lintegral_union ((hTmeas hE).inter measurableSet_Ioo) hdisj12]
  have hsplit_rhs :
      ∫⁻ x in E ∩ Icc 0 1, ENNReal.ofReal (h x) =
        ∫⁻ x in E ∩ Ioo 0 1, ENNReal.ofReal (h x) := by
    have hae : (E ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] E ∩ Ioo 0 1 := by
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ)))
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_Ioo, mem_union,
        mem_singleton_iff] at hx ⊢
      by_contra! hne
      apply hx
      constructor
      · rintro ⟨hxE, hx0', hx1'⟩
        exact ⟨hxE, lt_of_le_of_ne hx0' (Ne.symm hne.1), lt_of_le_of_ne hx1' hne.2⟩
      · rintro ⟨hxE, hx0', hx1'⟩
        exact ⟨hxE, le_of_lt hx0', le_of_lt hx1'⟩
    have hres : volume.restrict (E ∩ Icc 0 1) = volume.restrict (E ∩ Ioo 0 1) :=
      Measure.restrict_congr_set hae
    rw [hres]
  rw [Measure.restrict_restrict (hTmeas hE), Measure.restrict_restrict hE, hsplit_lhs, hsplit_rhs,
    hsingle M₁ le_rfl (by linarith) hbranch₁ hsurj₁ hden₁,
    hsingle M₂ (le_of_lt hp₁) (le_of_lt hp₂) hbranch₂ hsurj₂ hden₂,
    hsingle M₃ (by linarith) le_rfl hbranch₃ hsurj₃ hden₃]
  have hmeas_term (M : Matrix (Fin 2) (Fin 2) ℝ) :
      Measurable fun x ↦ ENNReal.ofReal (h (mobiusEval M x) * mobiusJacobian M x) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact hhmeas.comp ((measurable_const.add (measurable_const.mul measurable_id)).div
        (measurable_const.add (measurable_const.mul measurable_id)))
    · exact measurable_const.div
        ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)
  have h12 : Measurable fun x ↦
      ENNReal.ofReal (h (mobiusEval M₁ x) * mobiusJacobian M₁ x) +
        ENNReal.ofReal (h (mobiusEval M₂ x) * mobiusJacobian M₂ x) :=
    (hmeas_term M₁).add (hmeas_term M₂)
  rw [← lintegral_add_left (hmeas_term M₁), ← lintegral_add_left h12]
  refine setLIntegral_congr_fun (hE.inter measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := hx.2
  have h1_nonneg : 0 ≤ h (mobiusEval M₁ x) * mobiusJacobian M₁ x :=
    mul_nonneg
      (hhnonneg _ ⟨by linarith [(hbranch₁ x hx01).1.1], by linarith [(hbranch₁ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₁ x)
  have h2_nonneg : 0 ≤ h (mobiusEval M₂ x) * mobiusJacobian M₂ x :=
    mul_nonneg
      (hhnonneg _ ⟨by linarith [(hbranch₂ x hx01).1.1], by linarith [(hbranch₂ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₂ x)
  have h3_nonneg : 0 ≤ h (mobiusEval M₃ x) * mobiusJacobian M₃ x :=
    mul_nonneg
      (hhnonneg _ ⟨by linarith [(hbranch₃ x hx01).1.1], by linarith [(hbranch₃ x hx01).1.2]⟩)
      (mobiusJacobian_nonneg M₃ x)
  rw [← ENNReal.ofReal_add h1_nonneg h2_nonneg,
    ← ENNReal.ofReal_add (add_nonneg h1_nonneg h2_nonneg) h3_nonneg, hkuzmin x hx01]

end RealAnalytics

section OneStepExtension

/-- Three-branch $1$-step extension map from Section 0:
$T(x) = \frac{x}{1 - 2x}$ on $[0, 1/3]$, $\frac{1}{x} - 2$ on $(1/3, 1/2]$, and $\frac{1}{x} - 1$
on $(1/2, 1]$. -/
noncomputable def oneStepExtensionMap (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then x / (1 - 2 * x)
  else if x ≤ 1 / 2 then 1 / x - 2
  else 1 / x - 1

/-- First inverse branch matrix $V_0(x) = \frac{x}{1 + 2x}$ of `oneStepExtensionMap`. -/
def oneStepBranchMat0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

/-- Second inverse branch matrix $V_1(x) = \frac{1}{2 + x}$ of `oneStepExtensionMap`. -/
def oneStepBranchMat1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

/-- Third inverse branch matrix $V_2(x) = \frac{1}{1 + x}$ of `oneStepExtensionMap`. -/
def oneStepBranchMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

lemma mobiusEval_oneStepBranchMat0 (x : ℝ) :
    mobiusEval oneStepBranchMat0 x = x / (1 + 2 * x) := by
  simp [mobiusEval_def, oneStepBranchMat0]

lemma mobiusEval_oneStepBranchMat1 (x : ℝ) :
    mobiusEval oneStepBranchMat1 x = 1 / (2 + x) := by
  simp [mobiusEval_def, oneStepBranchMat1]

lemma mobiusEval_oneStepBranchMat2 (x : ℝ) :
    mobiusEval oneStepBranchMat2 x = 1 / (1 + x) := by
  simp [mobiusEval_def, oneStepBranchMat2]

lemma mobiusJacobian_oneStepBranchMat0 (x : ℝ) :
    mobiusJacobian oneStepBranchMat0 x = 1 / (1 + 2 * x) ^ 2 := by
  simp [mobiusJacobian_def, oneStepBranchMat0, Matrix.det_fin_two]

lemma mobiusJacobian_oneStepBranchMat1 (x : ℝ) :
    mobiusJacobian oneStepBranchMat1 x = 1 / (2 + x) ^ 2 := by
  simp [mobiusJacobian_def, oneStepBranchMat1, Matrix.det_fin_two]

lemma mobiusJacobian_oneStepBranchMat2 (x : ℝ) :
    mobiusJacobian oneStepBranchMat2 x = 1 / (1 + x) ^ 2 := by
  simp [mobiusJacobian_def, oneStepBranchMat2, Matrix.det_fin_two]

/-- Non-rational infinite-pole invariant density of the $1$-step extension map:
$h(x) = \sum_{j=0}^\infty \frac{1}{(1 + 2 j x)(1 + (2 j + 1) x)}$. -/
noncomputable def oneStepExtensionDensity (x : ℝ) : ℝ :=
  ∑' j : ℕ, 1 / ((1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x))

/-- Summability of the infinite-pole series defining `oneStepExtensionDensity x` for $x > 0$. -/
theorem summable_oneStepExtensionDensity {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ ↦ 1 / ((1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x)) := by
  have hsq : Summable fun j : ℕ ↦ 1 / (j : ℝ) ^ (2 : ℝ) :=
    (Real.summable_nat_rpow_inv.mpr one_lt_two).congr fun n ↦ by simp [one_div]
  have h0_summ : Summable fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0 :=
    (hasSum_single 0 fun _ h ↦ by simp [h]).summable
  have hcomp : Summable fun j : ℕ ↦
      (1 / (4 * x ^ 2)) * (1 / (j : ℝ) ^ (2 : ℝ)) + (if j = 0 then (1 : ℝ) else 0) :=
    (hsq.mul_left (1 / (4 * x ^ 2))).add h0_summ
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hcomp
  · positivity
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, one_mul, ↓reduceIte]
      have hle : (1 : ℝ) ≤ 1 + x := by linarith
      have hdiv : 1 / (1 + x) ≤ 1 := div_le_one_of_le₀ hle (by positivity)
      have hnonneg : 0 ≤ 1 / (4 * x ^ 2) * (1 / (0 : ℝ) ^ (2 : ℝ)) := by positivity
      linarith
    · simp only [hj0, ↓reduceIte, add_zero]
      have hj : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj0)
      have h1 : 2 * (j : ℝ) * x ≤ 1 + 2 * (j : ℝ) * x := by linarith
      have h2 : 2 * (j : ℝ) * x ≤ 1 + (2 * (j : ℝ) + 1) * x := by nlinarith
      have hprod : 4 * x ^ 2 * (j : ℝ) ^ 2 ≤
          (1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x) := by
        calc 4 * x ^ 2 * (j : ℝ) ^ 2 = (2 * (j : ℝ) * x) * (2 * (j : ℝ) * x) := by ring
          _ ≤ (1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      calc 1 / ((1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x))
          ≤ 1 / (4 * x ^ 2 * (j : ℝ) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hprod
        _ = (1 / (4 * x ^ 2)) * (1 / (j : ℝ) ^ (2 : ℝ)) := by norm_cast; ring

/-- Partial-fraction identity for `oneStepExtensionDensity`:
$h(x) = \frac{1}{x} \sum_{j=0}^\infty \left(\frac{1}{1 + 2 j x} - \frac{1}{1 + (2 j + 1) x}\right)$
for all $x > 0$. -/
theorem oneStepExtensionDensity_eq_inv_mul_tsum {x : ℝ} (hx : 0 < x) :
    oneStepExtensionDensity x =
      (1 / x) * ∑' j : ℕ, (1 / (1 + 2 * (j : ℝ) * x) - 1 / (1 + (2 * (j : ℝ) + 1) * x)) := by
  rw [oneStepExtensionDensity, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have h1 : 1 + 2 * (j : ℝ) * x ≠ 0 := by positivity
  have h2 : 1 + (2 * (j : ℝ) + 1) * x ≠ 0 := by positivity
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp [h1, h2, hx0]
  ring

/-- Kuzmin's equation for the $1$-step extension map and its infinite-pole invariant density:
$h(V_0(x)) \omega_0(x) + h(V_1(x)) \omega_1(x) + h(V_2(x)) \omega_2(x) = h(x)$ for all $x > 0$. -/
theorem kuzmin_oneStepExtension {x : ℝ} (hx : 0 < x) :
    oneStepExtensionDensity (mobiusEval oneStepBranchMat0 x) *
        mobiusJacobian oneStepBranchMat0 x +
      oneStepExtensionDensity (mobiusEval oneStepBranchMat1 x) *
        mobiusJacobian oneStepBranchMat1 x +
      oneStepExtensionDensity (mobiusEval oneStepBranchMat2 x) *
        mobiusJacobian oneStepBranchMat2 x =
      oneStepExtensionDensity x := by
  have hV0_pos : 0 < mobiusEval oneStepBranchMat0 x := by
    rw [mobiusEval_oneStepBranchMat0]; positivity
  have hV1_pos : 0 < mobiusEval oneStepBranchMat1 x := by
    rw [mobiusEval_oneStepBranchMat1]; positivity
  have hV2_pos : 0 < mobiusEval oneStepBranchMat2 x := by
    rw [mobiusEval_oneStepBranchMat2]; positivity
  have h0_term :
      oneStepExtensionDensity (mobiusEval oneStepBranchMat0 x) *
        mobiusJacobian oneStepBranchMat0 x =
      ∑' j : ℕ, 1 / ((1 + 2 * ((j + 1 : ℕ) : ℝ) * x) *
        (1 + (2 * ((j + 1 : ℕ) : ℝ) + 1) * x)) := by
    rw [oneStepExtensionDensity, mobiusEval_oneStepBranchMat0, mobiusJacobian_oneStepBranchMat0,
      ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    have hd : 1 + 2 * x ≠ 0 := by positivity
    have h1 : 1 + 2 * ((j + 1 : ℕ) : ℝ) * x ≠ 0 := by positivity
    have h2 : 1 + (2 * ((j + 1 : ℕ) : ℝ) + 1) * x ≠ 0 := by positivity
    push_cast
    have hf1 : 1 + 2 * (j : ℝ) * (x / (1 + 2 * x)) =
        (1 + 2 * ((j : ℝ) + 1) * x) / (1 + 2 * x) := by
      field_simp [hd]; ring
    have hf2 : 1 + (2 * (j : ℝ) + 1) * (x / (1 + 2 * x)) =
        (1 + (2 * ((j : ℝ) + 1) + 1) * x) / (1 + 2 * x) := by
      field_simp [hd]; ring
    rw [hf1, hf2]
    field_simp [hd, h1, h2]
  have h12_term :
      oneStepExtensionDensity (mobiusEval oneStepBranchMat1 x) *
        mobiusJacobian oneStepBranchMat1 x +
      oneStepExtensionDensity (mobiusEval oneStepBranchMat2 x) *
        mobiusJacobian oneStepBranchMat2 x =
      1 / (1 + x) := by
    have s1 := (summable_oneStepExtensionDensity hV1_pos).mul_right
      (mobiusJacobian oneStepBranchMat1 x)
    have s2 := (summable_oneStepExtensionDensity hV2_pos).mul_right
      (mobiusJacobian oneStepBranchMat2 x)
    rw [oneStepExtensionDensity, oneStepExtensionDensity,
      ← tsum_mul_right, ← tsum_mul_right, add_comm, ← s2.tsum_add s1]
    have htele : (fun j : ℕ ↦
        1 / ((1 + 2 * (j : ℝ) * mobiusEval oneStepBranchMat2 x) *
          (1 + (2 * (j : ℝ) + 1) * mobiusEval oneStepBranchMat2 x)) *
          mobiusJacobian oneStepBranchMat2 x +
        1 / ((1 + 2 * (j : ℝ) * mobiusEval oneStepBranchMat1 x) *
          (1 + (2 * (j : ℝ) + 1) * mobiusEval oneStepBranchMat1 x)) *
          mobiusJacobian oneStepBranchMat1 x) =
        fun j : ℕ ↦ (1 / (1 + 2 * (j : ℝ) + x) - 1 / (1 + 2 * ((j + 1 : ℕ) : ℝ) + x)) := by
      ext j
      rw [mobiusEval_oneStepBranchMat1, mobiusJacobian_oneStepBranchMat1,
        mobiusEval_oneStepBranchMat2, mobiusJacobian_oneStepBranchMat2]
      have hd1 : 1 + x ≠ 0 := by positivity
      have hd2 : 2 + x ≠ 0 := by positivity
      have ha : 1 + 2 * (j : ℝ) + x ≠ 0 := by positivity
      have hb : 2 + 2 * (j : ℝ) + x ≠ 0 := by positivity
      have hc : 3 + 2 * (j : ℝ) + x ≠ 0 := by positivity
      have hd3 : 1 + 2 * ((j + 1 : ℕ) : ℝ) + x ≠ 0 := by positivity
      have hf1 : 1 + 2 * (j : ℝ) * (1 / (1 + x)) = (1 + 2 * (j : ℝ) + x) / (1 + x) := by
        field_simp [hd1]; ring
      have hf2 : 1 + (2 * (j : ℝ) + 1) * (1 / (1 + x)) = (2 + 2 * (j : ℝ) + x) / (1 + x) := by
        field_simp [hd1]; ring
      have hf3 : 1 + 2 * (j : ℝ) * (1 / (2 + x)) = (2 + 2 * (j : ℝ) + x) / (2 + x) := by
        field_simp [hd2]; ring
      have hf4 : 1 + (2 * (j : ℝ) + 1) * (1 / (2 + x)) = (3 + 2 * (j : ℝ) + x) / (2 + x) := by
        field_simp [hd2]; ring
      rw [hf1, hf2, hf3, hf4]
      push_cast
      field_simp [hd1, hd2, ha, hb, hc, hd3]
      ring
    rw [htele]
    have ht : Tendsto (fun j : ℕ ↦ 1 / (1 + 2 * (j : ℝ) + x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right atTop x
        (tendsto_atTop_add_const_left atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
    have hsum_tele : HasSum
        (fun j : ℕ ↦ 1 / (1 + 2 * (j : ℝ) + x) - 1 / (1 + 2 * ((j + 1 : ℕ) : ℝ) + x))
        (1 / (1 + x)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n,
            (1 / (1 + 2 * (j : ℝ) + x) - 1 / (1 + 2 * ((j + 1 : ℕ) : ℝ) + x)) =
            1 / (1 + 2 * (0 : ℕ) + x) - 1 / (1 + 2 * (n : ℝ) + x) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        simp_rw [hpart]
        simpa using tendsto_const_nhds.sub ht
      · intro j
        have ha : 0 < 1 + 2 * (j : ℝ) + x := by positivity
        push_cast
        exact sub_nonneg.mpr (one_div_le_one_div_of_le ha (by linarith))
    exact hsum_tele.tsum_eq
  rw [add_assoc, h12_term, h0_term, add_comm, oneStepExtensionDensity]
  have hsplit := (summable_oneStepExtensionDensity hx).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  simpa using hsplit

/-- First inverse branch identity $V_0(x) \in (0, 1/3)$ and $T(V_0(x)) = x$ for $x \in (0, 1)$. -/
theorem oneStepExtensionMap_branch0 :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval oneStepBranchMat0 x ∈ Ioo 0 (1 / 3) ∧
        oneStepExtensionMap (mobiusEval oneStepBranchMat0 x) = x := by
  intro x ⟨hx0, hx1⟩
  rw [mobiusEval_oneStepBranchMat0]
  have hd : 0 < 1 + 2 * x := by linarith
  have hpos : 0 < x / (1 + 2 * x) := div_pos hx0 hd
  have hlt : x / (1 + 2 * x) < 1 / 3 := by
    rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 3)]
    linarith
  refine ⟨⟨hpos, hlt⟩, ?_⟩
  simp only [oneStepExtensionMap, le_of_lt hlt, ↓reduceIte]
  have hsub : 1 - 2 * (x / (1 + 2 * x)) = 1 / (1 + 2 * x) := by
    field_simp [ne_of_gt hd]; ring
  rw [hsub, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (ne_of_gt hd)]

/-- Surjectivity of $V_0$ from $(0, 1)$ onto $(0, 1/3)$. -/
theorem oneStepExtensionMap_surj0 :
    ∀ y ∈ Ioo (0 : ℝ) (1 / 3), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval oneStepBranchMat0 x = y := by
  intro y ⟨hy0, hy13⟩
  have hd : 0 < 1 - 2 * y := by linarith
  refine ⟨y / (1 - 2 * y), ⟨div_pos hy0 hd, ?_⟩, ?_⟩
  · rw [div_lt_one hd]
    linarith
  · rw [mobiusEval_oneStepBranchMat0]
    have hd' : 1 + 2 * (y / (1 - 2 * y)) = 1 / (1 - 2 * y) := by
      field_simp [ne_of_gt hd]; ring
    rw [hd', div_div_div_cancel_right₀ (ne_of_gt hd), div_one]

/-- Second inverse branch identity $V_1(x) \in (1/3, 1/2)$ and $T(V_1(x)) = x$ for
$x \in (0, 1)$. -/
theorem oneStepExtensionMap_branch1 :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval oneStepBranchMat1 x ∈ Ioo (1 / 3) (1 / 2) ∧
        oneStepExtensionMap (mobiusEval oneStepBranchMat1 x) = x := by
  intro x ⟨hx0, hx1⟩
  rw [mobiusEval_oneStepBranchMat1]
  have hd : 0 < 2 + x := by linarith
  have hgt : 1 / 3 < 1 / (2 + x) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hd]
    linarith
  have hlt : 1 / (2 + x) < 1 / 2 := by
    rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨⟨hgt, hlt⟩, ?_⟩
  simp only [oneStepExtensionMap, not_le.mpr hgt, le_of_lt hlt, ↓reduceIte, one_div_one_div]
  ring

/-- Surjectivity of $V_1$ from $(0, 1)$ onto $(1/3, 1/2)$. -/
theorem oneStepExtensionMap_surj1 :
    ∀ y ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval oneStepBranchMat1 x = y := by
  intro y ⟨hy13, hy12⟩
  have hy0 : 0 < y := by linarith
  refine ⟨1 / y - 2, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_pos, lt_div_iff₀ hy0]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hy0]
    linarith
  · rw [mobiusEval_oneStepBranchMat1, add_sub_cancel, one_div_one_div]

/-- Third inverse branch identity $V_2(x) \in (1/2, 1)$ and $T(V_2(x)) = x$ for
$x \in (0, 1)$. -/
theorem oneStepExtensionMap_branch2 :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      mobiusEval oneStepBranchMat2 x ∈ Ioo (1 / 2) 1 ∧
        oneStepExtensionMap (mobiusEval oneStepBranchMat2 x) = x := by
  intro x ⟨hx0, hx1⟩
  rw [mobiusEval_oneStepBranchMat2]
  have hd : 0 < 1 + x := by linarith
  have hgt : 1 / 2 < 1 / (1 + x) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
    linarith
  have hlt : 1 / (1 + x) < 1 := by
    rw [div_lt_one hd]
    linarith
  have hgt13 : (1 / 3 : ℝ) < 1 / (1 + x) := by linarith
  refine ⟨⟨hgt, hlt⟩, ?_⟩
  simp only [oneStepExtensionMap, not_le.mpr hgt13, not_le.mpr hgt, ↓reduceIte, one_div_one_div]
  ring

/-- Surjectivity of $V_2$ from $(0, 1)$ onto $(1/2, 1)$. -/
theorem oneStepExtensionMap_surj2 :
    ∀ y ∈ Ioo (1 / 2 : ℝ) 1, ∃ x ∈ Ioo (0 : ℝ) 1, mobiusEval oneStepBranchMat2 x = y := by
  intro y ⟨hy12, hy1⟩
  have hy0 : 0 < y := by linarith
  refine ⟨1 / y - 1, ⟨?_, ?_⟩, ?_⟩
  · rw [sub_pos, one_lt_div hy0]
    exact hy1
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hy0]
    linarith
  · rw [mobiusEval_oneStepBranchMat2, add_sub_cancel, one_div_one_div]

/-- Interval integral of the dual kernel $(1 + x y)^{-2}$ over $[2j, 2j + 1]$, recovering the
$j$-th summand of `oneStepExtensionDensity x` for $x > 0$. -/
theorem intervalIntegral_oneStepExtension_term (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ y in (2 * (j : ℝ))..(2 * (j : ℝ) + 1), 1 / (1 + x * y) ^ 2 =
      1 / ((1 + 2 * (j : ℝ) * x) * (1 + (2 * (j : ℝ) + 1) * x)) := by
  have hηθ : 2 * (j : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith
  have hpos : ∀ y ∈ Icc (2 * (j : ℝ)) (2 * (j : ℝ) + 1), 0 < 1 + x * y := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hxy : 0 ≤ x * y := mul_nonneg (le_of_lt hx) hy0
    linarith
  have h1 : 1 + 2 * (j : ℝ) * x ≠ 0 := by positivity
  have h2 : 1 + (2 * (j : ℝ) + 1) * x ≠ 0 := by positivity
  rw [intervalIntegral_dualKernel_eq hηθ hpos,
    dualIntervalDensity_eq_sub_div (2 * (j : ℝ)) (2 * (j : ℝ) + 1) x h1 h2]
  ring

/-- Measurability of the piecewise fractional linear map `oneStepExtensionMap`. -/
theorem measurable_oneStepExtensionMap : Measurable oneStepExtensionMap := by
  unfold oneStepExtensionMap
  refine Measurable.ite measurableSet_Iic
    (measurable_id.div (measurable_const.sub (measurable_const.mul measurable_id)))
    (Measurable.ite measurableSet_Iic
      ((measurable_const.div measurable_id).sub measurable_const)
      ((measurable_const.div measurable_id).sub measurable_const))

/-- Measurability of the infinite-pole invariant density `oneStepExtensionDensity`. -/
theorem measurable_oneStepExtensionDensity : Measurable oneStepExtensionDensity := by
  unfold oneStepExtensionDensity
  refine Measurable.tsum fun j ↦ ?_
  exact measurable_const.div
    ((measurable_const.add (measurable_const.mul measurable_id)).mul
      (measurable_const.add (measurable_const.mul measurable_id)))

/-- Measure invariance of $\mu = h(x)\,dx$ on $[0, 1]$ under the $1$-step extension map
`oneStepExtensionMap`. -/
theorem measurePreserving_oneStepExtension :
    let μ := (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (oneStepExtensionDensity x))
    MeasurePreserving oneStepExtensionMap μ μ := by
  refine measurePreserving_of_kuzmin_threeBranch oneStepExtensionMap
    oneStepBranchMat0 oneStepBranchMat1 oneStepBranchMat2 oneStepExtensionDensity
    (by norm_num) (by norm_num) (by norm_num)
    measurable_oneStepExtensionMap measurable_oneStepExtensionDensity ?_
    oneStepExtensionMap_branch0 oneStepExtensionMap_branch1 oneStepExtensionMap_branch2
    oneStepExtensionMap_surj0 oneStepExtensionMap_surj1 oneStepExtensionMap_surj2
    ?_ ?_ ?_ (fun x hx ↦ kuzmin_oneStepExtension hx.1)
  · intro x hx
    refine tsum_nonneg fun j ↦ ?_
    have hx0 : 0 ≤ x := hx.1
    positivity
  · intro x hx
    simp only [oneStepBranchMat0, Matrix.of_apply]
    linarith [hx.1]
  · intro x hx
    simp only [oneStepBranchMat1, Matrix.of_apply]
    linarith [hx.1]
  · intro x hx
    simp only [oneStepBranchMat2, Matrix.of_apply]
    linarith [hx.1]

end OneStepExtension

end Papers.arxiv_2602_19744
