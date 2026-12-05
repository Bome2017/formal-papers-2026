module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.AnisotropyPotentials
public import Papers.arxiv_2601_16122.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Magnetic Enthalpy and Variational Effective Field

Section 4 of `arXiv:2601.16122v1` under standard Lean axioms: magnetostatic, Zeeman, exchange,
and total magnetic enthalpies with partial gradients $\partial_{\bm{m}}\mathcal{H}$,
$\partial_{\bm{M}}\mathcal{H}$, and $\partial_{\nabla\bm{m}}\mathcal{H}$, continuum divergence
`tensorDivergence` bridged to `EuclideanSpace.coordPartialDeriv`, `EuclideanSpace.divergence`,
and $\mathrm{div}(\nabla\bm{m}) = \Delta\bm{m}$, variational effective fields, Galfenol
gyromagnetic bounds, and smooth counterexamples (`helicalUnitField`, including
`effectiveField_ne_printed_helical`) witnessing printed formula discrepancies.
-/

public section
noncomputable section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2601_16122

private lemma norm_vec3' (x y z : ℝ) : ‖vec3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    vec3_zero_apply, vec3_one_apply, vec3_two_apply]

private lemma hasGradientAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : E →L[ℝ] ℝ} {g x : E}
    (hf : HasFDerivAt f L x) (hL : ∀ v : E, L v = ⟪g, v⟫_ℝ) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hEq : L = InnerProductSpace.toDual ℝ E g := by
    ext v; rw [hL v, InnerProductSpace.toDual_apply_apply]
  rwa [← hEq]

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.add h₂.hasFDerivAt

private lemma hasGradientAt_const_mul_inner (c : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u ↦ c * ⟪H, u⟫_ℝ) (c • H) m := by
  refine hasGradientAt_of_hasFDerivAt (((innerSL ℝ H).hasFDerivAt (x := m)).const_mul c)
    fun v ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]

private lemma fderiv_comp_proj2 {f : ℝ → ℝ} {f' : ℝ} (x : EuclideanSpace ℝ (Fin 3))
    (hf : HasDerivAt f f' (x 2)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y 2)) x =
      f' • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
  (hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).fderiv

/-! ### Magnetostatic, Zeeman, Exchange, and Total Magnetic Enthalpies -/

section MagZeemanEnthalpy
variable (μ₀ Ms : ℝ) (m H : EuclideanSpace ℝ (Fin 3))

/-- Magnetostatic enthalpy density
$-\frac{1}{2}\mu_0 M_s\,\bm{m}\cdot\bm{H} - \mu_0\,\bm{H}\cdot\bm{H}$. -/
def magnetostaticEnthalpy : ℝ := -(1 / 2 : ℝ) * μ₀ * Ms * ⟪m, H⟫_ℝ - μ₀ * ⟪H, H⟫_ℝ
/-- Definitional unfolding of `magnetostaticEnthalpy`. -/
theorem magnetostaticEnthalpy_def :
    magnetostaticEnthalpy μ₀ Ms m H = -(1 / 2 : ℝ) * μ₀ * Ms * ⟪m, H⟫_ℝ - μ₀ * ⟪H, H⟫_ℝ := by rfl
/-- Evaluation of `magnetostaticEnthalpy` using $\|\bm{H}\|^2$ for the self-field term. -/
@[simp, grind =] theorem magnetostaticEnthalpy_apply :
    magnetostaticEnthalpy μ₀ Ms m H = -(1 / 2 : ℝ) * μ₀ * Ms * ⟪m, H⟫_ℝ - μ₀ * ‖H‖ ^ 2 := by
  rw [magnetostaticEnthalpy_def, real_inner_self_eq_norm_sq]
/-- Exact gradient of `magnetostaticEnthalpy` with respect to $\bm{m}$:
$-\frac{1}{2} \mu_0 M_s \bm{H}$. -/
theorem hasGradientAt_magnetostaticEnthalpy (μ₀ Ms : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u ↦ magnetostaticEnthalpy μ₀ Ms u H)
      ((-(1 / 2 : ℝ) * μ₀ * Ms) • H) m := by
  rw [show (fun u ↦ magnetostaticEnthalpy μ₀ Ms u H) =
    fun u ↦ (-(1 / 2 : ℝ) * μ₀ * Ms) * ⟪H, u⟫_ℝ - μ₀ * ⟪H, H⟫_ℝ from
      funext fun u ↦ by rw [magnetostaticEnthalpy_def, real_inner_comm]]
  exact (hasGradientAt_const_mul_inner (-(1 / 2 : ℝ) * μ₀ * Ms) H m).sub_const (μ₀ * ⟪H, H⟫_ℝ)
/-- Euclidean gradient of `u ↦ magnetostaticEnthalpy μ₀ Ms u H` at `m`. -/
theorem gradient_magnetostaticEnthalpy (μ₀ Ms : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun u ↦ magnetostaticEnthalpy μ₀ Ms u H) m = ((-(1 / 2 : ℝ) * μ₀ * Ms) • H) :=
  (hasGradientAt_magnetostaticEnthalpy μ₀ Ms H m).gradient

/-- Zeeman external-field enthalpy density
$\mathcal{H}^{\mathrm{Z}}(\bm{m}, \bm{H}) = -\mu_0 M_s \, \bm{m} \cdot \bm{H}$. -/
def zeemanEnthalpy : ℝ := -μ₀ * Ms * ⟪m, H⟫_ℝ
/-- Definitional unfolding of `zeemanEnthalpy`. -/
theorem zeemanEnthalpy_def : zeemanEnthalpy μ₀ Ms m H = -μ₀ * Ms * ⟪m, H⟫_ℝ := by rfl
/-- Evaluation of `zeemanEnthalpy` in terms of `magneticMoment Ms m`. -/
@[simp, grind =] theorem zeemanEnthalpy_apply :
    zeemanEnthalpy μ₀ Ms m H = -μ₀ * ⟪magneticMoment Ms m, H⟫_ℝ := by
  rw [zeemanEnthalpy_def, magneticMoment_def, inner_smul_left, conj_trivial]; ring
/-- Exact gradient of `zeemanEnthalpy` with respect to $\bm{m}$: $-\mu_0 M_s \bm{H}$. -/
theorem hasGradientAt_zeemanEnthalpy (μ₀ Ms : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun u ↦ zeemanEnthalpy μ₀ Ms u H) ((-μ₀ * Ms) • H) m := by
  rw [show (fun u ↦ zeemanEnthalpy μ₀ Ms u H) = fun u ↦ (-μ₀ * Ms) * ⟪H, u⟫_ℝ from
    funext fun u ↦ by rw [zeemanEnthalpy_def, real_inner_comm]]
  exact hasGradientAt_const_mul_inner (-μ₀ * Ms) H m
/-- Euclidean gradient of `u ↦ zeemanEnthalpy μ₀ Ms u H` at `m`. -/
theorem gradient_zeemanEnthalpy (μ₀ Ms : ℝ) (H m : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun u ↦ zeemanEnthalpy μ₀ Ms u H) m = (-μ₀ * Ms) • H :=
  (hasGradientAt_zeemanEnthalpy μ₀ Ms H m).gradient

end MagZeemanEnthalpy

/-- Micromagnetic exchange enthalpy density
$\mathcal{H}^{\mathrm{exc}}(\bm{G}) = A^{\mathrm{exc}} \sum_{i,j} G_{ij}^2$. -/
def exchangeEnthalpy (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Aexc * ∑ i, ∑ j, G i j ^ 2
/-- Definitional unfolding of `exchangeEnthalpy`. -/
theorem exchangeEnthalpy_def (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    exchangeEnthalpy Aexc G = Aexc * ∑ i, ∑ j, G i j ^ 2 := by rfl
/-- At zero gradient matrix, the exchange enthalpy vanishes. -/
theorem exchangeEnthalpy_zero (Aexc : ℝ) : exchangeEnthalpy Aexc 0 = 0 := by
  simp [exchangeEnthalpy_def]
/-- Trace representation of `exchangeEnthalpy`: $A^{\mathrm{exc}}\,\mathrm{tr}(\bm{G}^T\bm{G})$.
-/
@[simp, grind =] theorem exchangeEnthalpy_eq_trace (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    exchangeEnthalpy Aexc G = Aexc * (Gᵀ * G).trace := by
  rw [exchangeEnthalpy_def, Matrix.trace, Finset.sum_comm]
  refine congrArg (Aexc * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, sq]

section FrobeniusExchange
open scoped Matrix.Norms.Frobenius Topology

/-- Equivalence of `exchangeEnthalpy` with squared Frobenius norm:
$\mathcal{H}^{\mathrm{exc}}(\bm{G}) = A^{\mathrm{exc}} \|\bm{G}\|_F^2$. -/
theorem exchangeEnthalpy_eq_frobenius_norm_sq (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    exchangeEnthalpy Aexc G = Aexc * ‖G‖ ^ 2 := by
  rw [exchangeEnthalpy_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact congrArg (Aexc * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ sq _)

/-- Exact Frobenius gradient of `exchangeEnthalpy Aexc`:
$\frac{\partial \mathcal{H}^{\mathrm{exc}}}{\partial \bm{G}}(\bm{G}) =
  2 A^{\mathrm{exc}} \bm{G}$. -/
theorem hasGradientAt_exchangeEnthalpy (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    HasGradientAt (exchangeEnthalpy Aexc) ((2 * Aexc) • G) G := by
  rw [hasGradientAt_iff_tendsto]
  have hcont : Continuous (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦ |Aexc| * ‖x' - G‖) := by
    fun_prop
  have hlim : Filter.Tendsto (fun x' : Matrix (Fin 3) (Fin 3) ℝ ↦ |Aexc| * ‖x' - G‖)
      (𝓝 G) (𝓝 0) := by simpa only [sub_self, norm_zero, mul_zero] using hcont.tendsto G
  refine hlim.congr' (Filter.Eventually.of_forall fun x' ↦ ?_); dsimp only
  have hrem : exchangeEnthalpy Aexc x' - exchangeEnthalpy Aexc G - ⟪(2 * Aexc) • G, x' - G⟫_ℝ =
      Aexc * ‖x' - G‖ ^ 2 := by
    conv_lhs => enter [1, 1, 2]; rw [(add_sub_cancel G x').symm]
    rw [exchangeEnthalpy_eq_frobenius_norm_sq, exchangeEnthalpy_eq_frobenius_norm_sq,
      norm_add_sq_real, Matrix.frobenius_inner_smul_left, conj_trivial]; ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x' - G‖)]
  by_cases h0 : ‖x' - G‖ = 0
  · simp [h0]
  · rw [sq, mul_left_comm, inv_mul_cancel_left₀ h0]

/-- Frobenius gradient of `exchangeEnthalpy Aexc` at `G`. -/
@[simp, grind =] theorem gradient_exchangeEnthalpy (Aexc : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    gradient (exchangeEnthalpy Aexc) G = (2 * Aexc) • G :=
  (hasGradientAt_exchangeEnthalpy Aexc G).gradient

end FrobeniusExchange

section EnthalpyDefs
variable (μ₀ Ms Aexc : ℝ) (Hani : EuclideanSpace ℝ (Fin 3) → ℝ)
  (m : EuclideanSpace ℝ (Fin 3)) (G : Matrix (Fin 3) (Fin 3) ℝ) (H : EuclideanSpace ℝ (Fin 3))

/-- Total magnetic enthalpy density $\mathcal{H}(\bm{m}, \bm{G}, \bm{H})$. -/
def magneticEnthalpy : ℝ := magnetostaticEnthalpy μ₀ Ms m H + exchangeEnthalpy Aexc G + Hani m
/-- Definitional unfolding of `magneticEnthalpy`. -/
theorem magneticEnthalpy_def : magneticEnthalpy μ₀ Ms Aexc Hani m G H =
    magnetostaticEnthalpy μ₀ Ms m H + exchangeEnthalpy Aexc G + Hani m := by rfl
/-- Evaluation of `magneticEnthalpy` into magnetostatic, exchange-trace, and anisotropy terms. -/
@[simp, grind =] theorem magneticEnthalpy_apply : magneticEnthalpy μ₀ Ms Aexc Hani m G H =
    (-(1 / 2 : ℝ) * μ₀ * Ms * ⟪m, H⟫_ℝ - μ₀ * ‖H‖ ^ 2) + Aexc * (Gᵀ * G).trace + Hani m := by
  rw [magneticEnthalpy_def, magnetostaticEnthalpy_apply, exchangeEnthalpy_eq_trace]

/-- Total magnetic enthalpy density with Zeeman coupling $\mathcal{H}^{\mathrm{Z}}$. -/
def zeemanMagneticEnthalpy : ℝ := zeemanEnthalpy μ₀ Ms m H + exchangeEnthalpy Aexc G + Hani m
/-- Definitional unfolding of `zeemanMagneticEnthalpy`. -/
theorem zeemanMagneticEnthalpy_def : zeemanMagneticEnthalpy μ₀ Ms Aexc Hani m G H =
    zeemanEnthalpy μ₀ Ms m H + exchangeEnthalpy Aexc G + Hani m := by rfl
/-- Explicit decomposition of `zeemanMagneticEnthalpy`. -/
@[simp, grind =] theorem zeemanMagneticEnthalpy_apply :
    zeemanMagneticEnthalpy μ₀ Ms Aexc Hani m G H =
      -μ₀ * ⟪magneticMoment Ms m, H⟫_ℝ + Aexc * (Gᵀ * G).trace + Hani m := by
  rw [zeemanMagneticEnthalpy_def, zeemanEnthalpy_apply, exchangeEnthalpy_eq_trace]

end EnthalpyDefs

section EnthalpyGrads
variable (μ₀ Ms Aexc : ℝ) {Hani : EuclideanSpace ℝ (Fin 3) → ℝ}
  {gani m : EuclideanSpace ℝ (Fin 3)} (G : Matrix (Fin 3) (Fin 3) ℝ)
  (H : EuclideanSpace ℝ (Fin 3))

/-- Partial Euclidean gradient of `magneticEnthalpy` with respect to $\bm{m}$. -/
theorem hasGradientAt_magneticEnthalpy_m (hani : HasGradientAt Hani gani m) :
    HasGradientAt (fun u ↦ magneticEnthalpy μ₀ Ms Aexc Hani u G H)
      ((-(1 / 2 : ℝ) * μ₀ * Ms) • H + gani) m := by
  simpa only [magneticEnthalpy_def, add_zero] using
    hasGradientAt_add (hasGradientAt_add (hasGradientAt_magnetostaticEnthalpy μ₀ Ms H m)
      (hasGradientAt_const m (exchangeEnthalpy Aexc G))) hani

/-- Euclidean gradient of `magneticEnthalpy` with respect to $\bm{m}$. -/
theorem gradient_magneticEnthalpy_m (hani : DifferentiableAt ℝ Hani m) :
    gradient (fun u ↦ magneticEnthalpy μ₀ Ms Aexc Hani u G H) m =
      (-(1 / 2 : ℝ) * μ₀ * Ms) • H + gradient Hani m :=
  (hasGradientAt_magneticEnthalpy_m μ₀ Ms Aexc G H hani.hasGradientAt).gradient

/-- Partial Euclidean gradient of `zeemanMagneticEnthalpy` with respect to $\bm{m}$. -/
theorem hasGradientAt_zeemanMagneticEnthalpy_m (hani : HasGradientAt Hani gani m) :
    HasGradientAt (fun u ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani u G H)
      ((-μ₀ * Ms) • H + gani) m := by
  simpa only [zeemanMagneticEnthalpy_def, add_zero] using
    hasGradientAt_add (hasGradientAt_add (hasGradientAt_zeemanEnthalpy μ₀ Ms H m)
      (hasGradientAt_const m (exchangeEnthalpy Aexc G))) hani

/-- Euclidean gradient of `zeemanMagneticEnthalpy` with respect to $\bm{m}$. -/
theorem gradient_zeemanMagneticEnthalpy_m (hani : DifferentiableAt ℝ Hani m) :
    gradient (fun u ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani u G H) m =
      (-μ₀ * Ms) • H + gradient Hani m :=
  (hasGradientAt_zeemanMagneticEnthalpy_m μ₀ Ms Aexc G H hani.hasGradientAt).gradient

end EnthalpyGrads

/-- Literal partial gradient $\partial_{\bm{M}} \mathcal{H}$ with respect to $\bm{M} = M_s\bm{m}$
via the chain rule. -/
theorem hasGradientAt_magneticEnthalpy_M {μ₀ Ms : ℝ} (hMs : Ms ≠ 0) (Aexc : ℝ)
    {Hani : EuclideanSpace ℝ (Fin 3) → ℝ} {gani m : EuclideanSpace ℝ (Fin 3)}
    (G : Matrix (Fin 3) (Fin 3) ℝ) (H : EuclideanSpace ℝ (Fin 3))
    (hani : HasGradientAt Hani gani m) :
    HasGradientAt (fun M ↦ magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M) G H)
      ((-(1 / 2 : ℝ) * μ₀) • H + Ms⁻¹ • gani) (magneticMoment Ms m) := by
  have hm_eq : Ms⁻¹ • magneticMoment Ms m = m := by
    rw [magneticMoment_def, smul_smul, inv_mul_cancel₀ hMs, one_smul]
  have hf := (hasGradientAt_magneticEnthalpy_m μ₀ Ms Aexc G H hani).hasFDerivAt
  rw [← hm_eq] at hf
  refine hasGradientAt_of_hasFDerivAt (hf.comp (magneticMoment Ms m)
    (Ms⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt) fun v ↦ ?_
  change ⟪(-(1 / 2 : ℝ) * μ₀ * Ms) • H + gani, Ms⁻¹ • v⟫_ℝ =
    ⟪(-(1 / 2 : ℝ) * μ₀) • H + Ms⁻¹ • gani, v⟫_ℝ
  simp only [inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
  linear_combination (-(1 / 2 : ℝ) * μ₀ * ⟪H, v⟫_ℝ) * inv_mul_cancel₀ hMs

section FrobeniusTotalEnthalpy
open scoped Matrix.Norms.Frobenius
variable (μ₀ Ms Aexc : ℝ) (Hani : EuclideanSpace ℝ (Fin 3) → ℝ)
  (m : EuclideanSpace ℝ (Fin 3)) (G : Matrix (Fin 3) (Fin 3) ℝ) (H : EuclideanSpace ℝ (Fin 3))

/-- Partial Frobenius gradient of `magneticEnthalpy` with respect to $\bm{G} = \nabla \bm{m}$. -/
theorem hasGradientAt_magneticEnthalpy_G :
    HasGradientAt (fun M ↦ magneticEnthalpy μ₀ Ms Aexc Hani m M H) ((2 * Aexc) • G) G := by
  simpa only [magneticEnthalpy_def, zero_add, add_zero] using
    hasGradientAt_add (hasGradientAt_add (hasGradientAt_const G (magnetostaticEnthalpy μ₀ Ms m H))
      (hasGradientAt_exchangeEnthalpy Aexc G)) (hasGradientAt_const G (Hani m))
/-- Frobenius gradient of `M ↦ magneticEnthalpy μ₀ Ms Aexc Hani m M H` at `G`. -/
theorem gradient_magneticEnthalpy_G :
    gradient (fun M ↦ magneticEnthalpy μ₀ Ms Aexc Hani m M H) G = (2 * Aexc) • G :=
  (hasGradientAt_magneticEnthalpy_G μ₀ Ms Aexc Hani m G H).gradient
/-- Partial Frobenius gradient of `zeemanMagneticEnthalpy` with respect to $\bm{G}$. -/
theorem hasGradientAt_zeemanMagneticEnthalpy_G :
    HasGradientAt (fun M ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani m M H) ((2 * Aexc) • G) G := by
  simpa only [zeemanMagneticEnthalpy_def, zero_add, add_zero] using
    hasGradientAt_add (hasGradientAt_add (hasGradientAt_const G (zeemanEnthalpy μ₀ Ms m H))
      (hasGradientAt_exchangeEnthalpy Aexc G)) (hasGradientAt_const G (Hani m))
/-- Frobenius gradient of `M ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani m M H` at `G`. -/
theorem gradient_zeemanMagneticEnthalpy_G :
    gradient (fun M ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani m M H) G = (2 * Aexc) • G :=
  (hasGradientAt_zeemanMagneticEnthalpy_G μ₀ Ms Aexc Hani m G H).gradient

end FrobeniusTotalEnthalpy

/-! ### Continuum Tensor Divergence and PDE Bridge to `Laplacian.laplacian` -/

/-- Row-wise continuum divergence $(\mathrm{div}\,\bm{\Pi})_i(x)
= \sum_{j=1}^3 \partial_{x_j}\Pi_{ij}(x)$. -/
def tensorDivergence (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ P y i j) x (anisoAxis j)
/-- Definitional unfolding of `tensorDivergence`. -/
theorem tensorDivergence_def (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : tensorDivergence P x =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, fderiv ℝ (fun y ↦ P y i j) x (anisoAxis j) := by rfl
/-- Coordinate evaluation of `tensorDivergence P x`. -/
@[simp, grind =] theorem tensorDivergence_apply
    (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tensorDivergence P x i = ∑ j : Fin 3, fderiv ℝ (fun y ↦ P y i j) x (anisoAxis j) := by rfl
/-- The tensor divergence of a spatially constant matrix field vanishes. -/
@[simp] theorem tensorDivergence_const (C : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : tensorDivergence (fun _ ↦ C) x = 0 := by ext i; simp
/-- Scalar-multiplication linearity: $\mathrm{div}(c \bm{\Pi}) = c \, \mathrm{div}\,\bm{\Pi}$. -/
theorem tensorDivergence_smul (c : ℝ)
    (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tensorDivergence (fun y ↦ c • P y) x = c • tensorDivergence P x := by
  ext i
  simp only [tensorDivergence_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ c * P y i j) = c • fun y ↦ P y i j := rfl
  rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Entrywise formula $(\nabla \bm{m}(y))_{ij} = (D\bm{m}(y)\,\bm{a}_j)_i$. -/
theorem deformationMatrix_apply_eq_fderiv (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Matrix.deformationMatrix m y i j = (fderiv ℝ m y (anisoAxis j)) i := by
  have hmul := congrArg (· i) (Matrix.deformationMatrix_mulVec m y (anisoAxis j))
  change (Matrix.deformationMatrix m y *ᵥ (anisoAxis j).ofLp) i = _ at hmul
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hmul
  fin_cases j <;> simpa using hmul

/-- Spatial exchange flux tensor field $\bm{\Pi}(x) = 2 A^{\mathrm{exc}} \nabla \bm{m}(x)$. -/
def exchangeFluxField (Aexc : ℝ) (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * Aexc) • Matrix.deformationMatrix m x
/-- Definitional unfolding of `exchangeFluxField`. -/
theorem exchangeFluxField_def (Aexc : ℝ) (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    exchangeFluxField Aexc m x = (2 * Aexc) • Matrix.deformationMatrix m x := by rfl
/-- Entrywise evaluation of `exchangeFluxField`. -/
@[simp, grind =] theorem exchangeFluxField_apply (Aexc : ℝ)
    (m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    exchangeFluxField Aexc m x i j = 2 * Aexc * Matrix.deformationMatrix m x i j := by rfl

section ExchangeFluxGradient
open scoped Matrix.Norms.Frobenius
/-- `exchangeFluxField Aexc m x` equals $\partial\mathcal{H}/\partial\nabla\bm{m}$. -/
theorem exchangeFluxField_eq_gradient (μ₀ Ms Aexc : ℝ) (Hani : EuclideanSpace ℝ (Fin 3) → ℝ)
    (m H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    exchangeFluxField Aexc m x = gradient
      (fun G ↦ magneticEnthalpy μ₀ Ms Aexc Hani (m x) G (H x)) (Matrix.deformationMatrix m x) := by
  rw [gradient_magneticEnthalpy_G, exchangeFluxField_def]
end ExchangeFluxGradient

/-- Continuum PDE bridge: for every $C^2$ vector field $\bm{m}$ at $x$,
$\mathrm{div}(\nabla \bm{m})(x) = \Delta \bm{m}(x)$. -/
theorem tensorDivergence_deformationMatrix_eq_laplacian
    {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hm : ContDiffAt ℝ 2 m x) :
    tensorDivergence (Matrix.deformationMatrix m) x = Laplacian.laplacian m x := by
  have hm_fderiv : DifferentiableAt ℝ (fderiv ℝ m) x :=
    (hm.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis m
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  ext i; rw [tensorDivergence_apply, hlap, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [basisFun_eq_anisoAxis]
  have hentry : (fun y ↦ Matrix.deformationMatrix m y i j) =
      ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ fderiv ℝ m y (anisoAxis j)) :=
    funext fun y ↦ deformationMatrix_apply_eq_fderiv m y i j
  rw [hentry, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    (hm_fderiv.clm_apply (differentiableAt_const _)), ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_clm_apply hm_fderiv (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    EuclideanSpace.coe_proj, iteratedFDeriv_two_apply m x ![anisoAxis j, anisoAxis j],
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Componentwise bridge linking `tensorDivergence` to `EuclideanSpace.coordPartialDeriv`. -/
theorem tensorDivergence_eq_coordPartialDeriv
    (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tensorDivergence P x i =
      ∑ j : Fin 3, EuclideanSpace.coordPartialDeriv j (fun y ↦ P y i j) x := by
  rw [tensorDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.coordPartialDeriv_def, anisoAxis_def]

/-- For a row-differentiable tensor field `P` at `x`, the $i$-th component of
`tensorDivergence P x` agrees with `EuclideanSpace.divergence` of the $i$-th row. -/
theorem tensorDivergence_apply_eq_divergence
    (P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (hP : DifferentiableAt ℝ (fun y ↦ P y i) x) :
    tensorDivergence P x i =
      EuclideanSpace.divergence (fun y ↦ WithLp.toLp 2 (P y i)) x := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hF : DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (P y i)) x := e.differentiableAt.comp x hP
  rw [EuclideanSpace.divergence_eq_sum_coordPartialDeriv_comp hF, tensorDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.coordPartialDeriv_def, anisoAxis_def]

/-- Continuum PDE bridge: for every $C^2$ vector field $\bm{m}$ at $x$,
`tensorDivergence (Matrix.deformationMatrix m) x = EuclideanSpace.vecLaplacian m x`. -/
theorem tensorDivergence_deformationMatrix_eq_vecLaplacian
    {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hm : ContDiffAt ℝ 2 m x) :
    tensorDivergence (Matrix.deformationMatrix m) x = EuclideanSpace.vecLaplacian m x := by
  rw [tensorDivergence_deformationMatrix_eq_laplacian hm,
    EuclideanSpace.vecLaplacian_eq_innerProductSpace_laplacian hm]

/-- For every $C^2$ director field $\bm{m}$ at $x$,
$\mathrm{div}\,\bm{\Pi}(x) = 2 A^{\mathrm{exc}} \Delta \bm{m}(x)$. -/
theorem tensorDivergence_exchangeFluxField (Aexc : ℝ)
    {m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hm : ContDiffAt ℝ 2 m x) :
    tensorDivergence (exchangeFluxField Aexc m) x = (2 * Aexc) • Laplacian.laplacian m x := by
  have hfn : exchangeFluxField Aexc m = fun y ↦ (2 * Aexc) • Matrix.deformationMatrix m y := rfl
  rw [hfn, tensorDivergence_smul, tensorDivergence_deformationMatrix_eq_laplacian hm]

/-! ### Variational Effective Field Operators and Exact PDE Expansions -/

section VariationalFields
variable (μ₀ Ms Aexc : ℝ) (Hani : EuclideanSpace ℝ (Fin 3) → ℝ)
  (m H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))

/-- Unnormalized variational field
$\frac{1}{\mu_0}(\mathrm{div}\,\bm{\Pi} - \partial_{\bm{m}} \mathcal{H})$. -/
def unnormalizedVariationalField : EuclideanSpace ℝ (Fin 3) := (1 / μ₀) •
  (tensorDivergence (exchangeFluxField Aexc m) x - gradient
    (fun u ↦ magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x))
/-- Definitional unfolding of `unnormalizedVariationalField`. -/
theorem unnormalizedVariationalField_def : unnormalizedVariationalField μ₀ Ms Aexc Hani m H x =
    (1 / μ₀) • (tensorDivergence (exchangeFluxField Aexc m) x - gradient (fun u ↦
      magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x)) := by rfl
/-- Coordinate evaluation of `unnormalizedVariationalField`. -/
@[simp, grind =] theorem unnormalizedVariationalField_apply (i : Fin 3) :
    unnormalizedVariationalField μ₀ Ms Aexc Hani m H x i = (1 / μ₀) *
      (tensorDivergence (exchangeFluxField Aexc m) x i - gradient (fun u ↦
        magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x) i) := by rfl

/-- Saturation-normalized micromagnetic effective field $\bm{H}^{\mathrm{eff}}$. -/
def effectiveField : EuclideanSpace ℝ (Fin 3) := (1 / (μ₀ * Ms)) •
  (tensorDivergence (exchangeFluxField Aexc m) x - gradient
    (fun u ↦ magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x))
/-- Definitional unfolding of `effectiveField`. -/
theorem effectiveField_def : effectiveField μ₀ Ms Aexc Hani m H x = (1 / (μ₀ * Ms)) •
    (tensorDivergence (exchangeFluxField Aexc m) x - gradient (fun u ↦
      magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x)) := by rfl
/-- Coordinate evaluation of `effectiveField`. -/
@[simp, grind =] theorem effectiveField_apply (i : Fin 3) :
    effectiveField μ₀ Ms Aexc Hani m H x i = (1 / (μ₀ * Ms)) *
      (tensorDivergence (exchangeFluxField Aexc m) x i - gradient (fun u ↦
        magneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x) i) := by rfl

/-- Variational effective field via $\partial_{\bm{M}} \mathcal{H}$.
-/
def effectiveFieldByM : EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • ((1 / Ms) • tensorDivergence (exchangeFluxField Aexc m) x -
    gradient (fun M ↦ magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M)
      (Matrix.deformationMatrix m x) (H x)) (magneticMoment Ms (m x)))
/-- Definitional unfolding of `effectiveFieldByM`. -/
theorem effectiveFieldByM_def : effectiveFieldByM μ₀ Ms Aexc Hani m H x =
    (1 / μ₀) • ((1 / Ms) • tensorDivergence (exchangeFluxField Aexc m) x - gradient (fun M ↦
      magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M) (Matrix.deformationMatrix m x) (H x))
      (magneticMoment Ms (m x))) := by rfl
/-- Coordinate evaluation of `effectiveFieldByM`. -/
@[simp, grind =] theorem effectiveFieldByM_apply (i : Fin 3) :
    effectiveFieldByM μ₀ Ms Aexc Hani m H x i =
      (1 / μ₀) * ((1 / Ms) * tensorDivergence (exchangeFluxField Aexc m) x i - gradient (fun M ↦
        magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M) (Matrix.deformationMatrix m x) (H x))
        (magneticMoment Ms (m x)) i) := by rfl

/-- Literal variational field expression from  (`sec_examples.tex`,
line 23): $\frac{1}{\mu_0}(\mathrm{div}\,\bm{\Pi} - \partial_{\bm{M}}\mathcal{H})$ with
$\bm{\Pi} = \frac{\partial\mathcal{H}}{\partial\nabla\bm{m}}$. -/
def literalEffectiveFieldEq23 : EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • (tensorDivergence (exchangeFluxField Aexc m) x -
    gradient (fun M ↦ magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M)
      (Matrix.deformationMatrix m x) (H x)) (magneticMoment Ms (m x)))
/-- Definitional unfolding of `literalEffectiveFieldEq23`. -/
theorem literalEffectiveFieldEq23_def : literalEffectiveFieldEq23 μ₀ Ms Aexc Hani m H x =
    (1 / μ₀) • (tensorDivergence (exchangeFluxField Aexc m) x - gradient (fun M ↦
      magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M) (Matrix.deformationMatrix m x) (H x))
      (magneticMoment Ms (m x))) := by rfl
/-- Coordinate evaluation of `literalEffectiveFieldEq23`. -/
@[simp, grind =] theorem literalEffectiveFieldEq23_apply (i : Fin 3) :
    literalEffectiveFieldEq23 μ₀ Ms Aexc Hani m H x i =
      (1 / μ₀) * (tensorDivergence (exchangeFluxField Aexc m) x i - gradient (fun M ↦
        magneticEnthalpy μ₀ Ms Aexc Hani (Ms⁻¹ • M) (Matrix.deformationMatrix m x) (H x))
        (magneticMoment Ms (m x)) i) := by rfl

/-- Saturation-normalized Zeeman effective field derived from `zeemanMagneticEnthalpy`. -/
def zeemanEffectiveField : EuclideanSpace ℝ (Fin 3) := (1 / (μ₀ * Ms)) •
  (tensorDivergence (exchangeFluxField Aexc m) x - gradient
    (fun u ↦ zeemanMagneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x))
/-- Definitional unfolding of `zeemanEffectiveField`. -/
theorem zeemanEffectiveField_def : zeemanEffectiveField μ₀ Ms Aexc Hani m H x = (1 / (μ₀ * Ms)) •
    (tensorDivergence (exchangeFluxField Aexc m) x - gradient (fun u ↦
      zeemanMagneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x)) := by
  rfl
/-- Coordinate evaluation of `zeemanEffectiveField`. -/
@[simp, grind =] theorem zeemanEffectiveField_apply (i : Fin 3) :
    zeemanEffectiveField μ₀ Ms Aexc Hani m H x i = (1 / (μ₀ * Ms)) *
      (tensorDivergence (exchangeFluxField Aexc m) x i - gradient (fun u ↦
        zeemanMagneticEnthalpy μ₀ Ms Aexc Hani u (Matrix.deformationMatrix m x) (H x)) (m x) i) :=
  by rfl

/-- Right-hand side expression printed in the expanded effective-field formula. -/
def printedEffectiveFieldRHS : EuclideanSpace ℝ (Fin 3) :=
  ((2 * Aexc) / (μ₀ * Ms)) • Laplacian.laplacian m x + (1 / (μ₀ * Ms)) • H x -
    (1 / μ₀) • gradient Hani (m x)
/-- Definitional unfolding of `printedEffectiveFieldRHS`. -/
theorem printedEffectiveFieldRHS_def : printedEffectiveFieldRHS μ₀ Ms Aexc Hani m H x =
    ((2 * Aexc) / (μ₀ * Ms)) • Laplacian.laplacian m x + (1 / (μ₀ * Ms)) • H x -
      (1 / μ₀) • gradient Hani (m x) := by rfl
/-- Coordinate evaluation of `printedEffectiveFieldRHS`. -/
@[simp, grind =] theorem printedEffectiveFieldRHS_apply (i : Fin 3) :
    printedEffectiveFieldRHS μ₀ Ms Aexc Hani m H x i =
      ((2 * Aexc) / (μ₀ * Ms)) * Laplacian.laplacian m x i + (1 / (μ₀ * Ms)) * H x i -
        (1 / μ₀) * gradient Hani (m x) i := by rfl

end VariationalFields

section VariationalExpansions
variable {Hani : EuclideanSpace ℝ (Fin 3) → ℝ}
  {m H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}

/-- For $M_s \ne 0$ and differentiable $H_{\mathrm{ani}}$, `effectiveFieldByM = effectiveField`. -/
theorem effectiveFieldByM_eq_effectiveField {μ₀ Ms : ℝ} (hMs : Ms ≠ 0) (Aexc : ℝ)
    (hani : DifferentiableAt ℝ Hani (m x)) :
    effectiveFieldByM μ₀ Ms Aexc Hani m H x = effectiveField μ₀ Ms Aexc Hani m H x := by
  rw [effectiveFieldByM_def, effectiveField_def,
    (hasGradientAt_magneticEnthalpy_M hMs Aexc (Matrix.deformationMatrix m x) (H x)
      hani.hasGradientAt).gradient,
    gradient_magneticEnthalpy_m μ₀ Ms Aexc (Matrix.deformationMatrix m x) (H x) hani]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, one_div]
  field_simp [hMs]

/-- Exact expansion of `unnormalizedVariationalField` when $\mu_0 \ne 0$. -/
theorem unnormalizedVariationalField_eq {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) (Ms Aexc : ℝ)
    (hm : ContDiffAt ℝ 2 m x) (hani : DifferentiableAt ℝ Hani (m x)) :
    unnormalizedVariationalField μ₀ Ms Aexc Hani m H x =
      ((2 * Aexc) / μ₀) • Laplacian.laplacian m x + ((1 / 2 : ℝ) * Ms) • H x -
        (1 / μ₀) • gradient Hani (m x) := by
  rw [unnormalizedVariationalField_def, tensorDivergence_exchangeFluxField Aexc hm,
    gradient_magneticEnthalpy_m μ₀ Ms Aexc _ (H x) hani]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hμ₀]; ring

/-- Exact expansion of `literalEffectiveFieldEq23` when $\mu_0 \ne 0$ and $M_s \ne 0$. -/
theorem literalEffectiveFieldEq23_eq {μ₀ Ms : ℝ} (hμ₀ : μ₀ ≠ 0) (hMs : Ms ≠ 0) (Aexc : ℝ)
    (hm : ContDiffAt ℝ 2 m x) (hani : DifferentiableAt ℝ Hani (m x)) :
    literalEffectiveFieldEq23 μ₀ Ms Aexc Hani m H x =
      ((2 * Aexc) / μ₀) • Laplacian.laplacian m x + (1 / 2 : ℝ) • H x -
        (1 / (μ₀ * Ms)) • gradient Hani (m x) := by
  rw [literalEffectiveFieldEq23_def, tensorDivergence_exchangeFluxField Aexc hm,
    (hasGradientAt_magneticEnthalpy_M hMs Aexc (Matrix.deformationMatrix m x) (H x)
      hani.hasGradientAt).gradient]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hμ₀, hMs]; ring

/-- Exact expansion of `effectiveField` when $\mu_0 \ne 0$ and $M_s \ne 0$. -/
theorem effectiveField_eq {μ₀ Ms : ℝ} (hμ₀ : μ₀ ≠ 0) (hMs : Ms ≠ 0) (Aexc : ℝ)
    (hm : ContDiffAt ℝ 2 m x) (hani : DifferentiableAt ℝ Hani (m x)) :
    effectiveField μ₀ Ms Aexc Hani m H x =
      ((2 * Aexc) / (μ₀ * Ms)) • Laplacian.laplacian m x + (1 / 2 : ℝ) • H x -
        (1 / (μ₀ * Ms)) • gradient Hani (m x) := by
  rw [effectiveField_def, tensorDivergence_exchangeFluxField Aexc hm,
    gradient_magneticEnthalpy_m μ₀ Ms Aexc _ (H x) hani]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hμ₀, hMs]; ring

/-- Exact expansion of `zeemanEffectiveField` when $\mu_0 \ne 0$ and $M_s \ne 0$. -/
theorem zeemanEffectiveField_eq {μ₀ Ms : ℝ} (hμ₀ : μ₀ ≠ 0) (hMs : Ms ≠ 0) (Aexc : ℝ)
    (hm : ContDiffAt ℝ 2 m x) (hani : DifferentiableAt ℝ Hani (m x)) :
    zeemanEffectiveField μ₀ Ms Aexc Hani m H x =
      ((2 * Aexc) / (μ₀ * Ms)) • Laplacian.laplacian m x + H x -
        (1 / (μ₀ * Ms)) • gradient Hani (m x) := by
  rw [zeemanEffectiveField_def, tensorDivergence_exchangeFluxField Aexc hm,
    gradient_zeemanMagneticEnthalpy_m μ₀ Ms Aexc _ (H x) hani]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hμ₀, hMs]; ring

end VariationalExpansions

/-- For uniform magnetization and zero anisotropy, `zeemanEffectiveField` equals $\bm{H}(x)$. -/
theorem zeemanEffectiveField_const_zero_anisotropy {μ₀ Ms : ℝ} (hμ₀ : μ₀ ≠ 0) (hMs : Ms ≠ 0)
    (Aexc : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    zeemanEffectiveField μ₀ Ms Aexc (fun _ ↦ 0) (fun _ ↦ m₀) H x = H x := by
  rw [zeemanEffectiveField_eq hμ₀ hMs Aexc contDiffAt_const (differentiableAt_const 0)]; simp

/-! ### Fe$_{81.3}$Ga$_{18.7}$ Parameters, Gyromagnetic Bounds, and Counterexamples -/

/-- Strict positivity of `galfenolParams.μ₀`. -/
theorem galfenolParams_μ₀_pos : 0 < galfenolParams.μ₀ := by rw [galfenolParams_μ₀]; positivity
/-- Strict positivity of `galfenolParams.Ms`. -/
theorem galfenolParams_Ms_pos : 0 < galfenolParams.Ms := by rw [galfenolParams_Ms]; norm_num
/-- Strict positivity of `galfenolParams.Aexc`. -/
theorem galfenolParams_Aexc_pos : 0 < galfenolParams.Aexc := by rw [galfenolParams_Aexc]; norm_num
/-- Strict positivity of `galfenolParams.γ₀`. -/
theorem galfenolParams_γ₀_pos : 0 < galfenolParams.γ₀ := by rw [galfenolParams_γ₀]; norm_num
/-- Strict positivity of `galfenolParams.gyromagneticRatio`. -/
theorem galfenolParams_gyromagneticRatio_pos : 0 < galfenolParams.gyromagneticRatio := by
  rw [MicromagneticParams.gyromagneticRatio_apply]
  exact mul_pos galfenolParams_μ₀_pos galfenolParams_γ₀_pos

/-- Numerical enclosure of Galfenol's effective gyromagnetic ratio $\gamma = \mu_0 \gamma_0$:
$2.211 \times 10^5 < \gamma < 2.212 \times 10^5\,\mathrm{m/(A\cdot s)}$. -/
theorem gyromagneticRatio_galfenol_bounds :
    2.211e5 < galfenolParams.gyromagneticRatio ∧ galfenolParams.gyromagneticRatio < 2.212e5 := by
  rw [MicromagneticParams.gyromagneticRatio_apply, galfenolParams_μ₀, galfenolParams_γ₀]
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]

private lemma homogeneous_counterexample_ne (lhs : EuclideanSpace ℝ (Fin 3))
    (hlhs : lhs 2 = (1 / 2 : ℝ) * 1.432e6 * 1e6 ∨ lhs 2 = (1 / 2 : ℝ) * 1e6) :
    (∀ x : EuclideanSpace ℝ (Fin 3),
      ‖(fun _ : EuclideanSpace ℝ (Fin 3) ↦ anisoAxis 0) x‖ = 1) ∧
      ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ anisoAxis 0) ∧
      lhs ≠ printedEffectiveFieldRHS galfenolParams.μ₀ galfenolParams.Ms galfenolParams.Aexc
        (cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂)
        (fun _ ↦ anisoAxis 0) (fun _ ↦ vec3 0 0 1e6) 0 := by
  have hpos : 0 < galfenolParams.μ₀ * 1.432e6 := mul_pos galfenolParams_μ₀_pos (by norm_num)
  have hrhs : printedEffectiveFieldRHS galfenolParams.μ₀ galfenolParams.Ms galfenolParams.Aexc
      (cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂)
      (fun _ ↦ anisoAxis 0) (fun _ ↦ vec3 0 0 1e6) 0 2 =
      1 / (galfenolParams.μ₀ * 1.432e6) * 1e6 := by
    simp [printedEffectiveFieldRHS_apply, InnerProductSpace.laplacian_const, galfenolParams_Ms]
  have hμ1 : galfenolParams.μ₀ * 1.432e6 < 2 := by
    rw [galfenolParams_μ₀]; nlinarith [Real.pi_lt_d2]
  have hμ2 : 1 < galfenolParams.μ₀ * 1.432e6 := by
    rw [galfenolParams_μ₀]; nlinarith [Real.pi_gt_three]
  refine ⟨fun _ ↦ norm_anisoAxis 0, contDiff_const, fun hEq ↦ ?_⟩
  have h2 := (congrArg (· 2) hEq).trans hrhs
  rcases hlhs with h | h <;>
    linarith [one_div_lt_one_div_of_lt hpos hμ1, (div_lt_one hpos).mpr hμ2]

/-- Homogeneous counterexample witnessing that `unnormalizedVariationalField` differs from
`printedEffectiveFieldRHS` under `galfenolParams`. -/
theorem unnormalizedVariationalField_ne_printed_homogeneous :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ anisoAxis 0
    let H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ vec3 0 0 1e6
    (∀ x, ‖m x‖ = 1) ∧ ContDiff ℝ ⊤ m ∧
      unnormalizedVariationalField p.μ₀ p.Ms p.Aexc Hani m H 0 ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani m H 0 := by
  refine homogeneous_counterexample_ne _ (Or.inl ?_)
  rw [unnormalizedVariationalField_eq galfenolParams_μ₀_pos.ne' _ _ contDiffAt_const
    (differentiableAt_cubicAnisotropy _ _ (anisoAxis 0))]
  simp [InnerProductSpace.laplacian_const, galfenolParams_Ms]

/-- Homogeneous counterexample witnessing that `effectiveField` also differs from
`printedEffectiveFieldRHS` under `galfenolParams`. -/
theorem effectiveField_ne_printed_homogeneous :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ anisoAxis 0
    let H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ vec3 0 0 1e6
    (∀ x, ‖m x‖ = 1) ∧ ContDiff ℝ ⊤ m ∧
      effectiveField p.μ₀ p.Ms p.Aexc Hani m H 0 ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani m H 0 := by
  refine homogeneous_counterexample_ne _ (Or.inr ?_)
  rw [effectiveField_eq galfenolParams_μ₀_pos.ne' galfenolParams_Ms_pos.ne' _ contDiffAt_const
    (differentiableAt_cubicAnisotropy _ _ (anisoAxis 0))]
  simp [InnerProductSpace.laplacian_const]

/-- Homogeneous counterexample witnessing that `literalEffectiveFieldEq23` also differs from
`printedEffectiveFieldRHS` under `galfenolParams`. -/
theorem literalEffectiveFieldEq23_ne_printed_homogeneous :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ anisoAxis 0
    let H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ vec3 0 0 1e6
    (∀ x, ‖m x‖ = 1) ∧ ContDiff ℝ ⊤ m ∧
      literalEffectiveFieldEq23 p.μ₀ p.Ms p.Aexc Hani m H 0 ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani m H 0 := by
  refine homogeneous_counterexample_ne _ (Or.inr ?_)
  rw [literalEffectiveFieldEq23_eq galfenolParams_μ₀_pos.ne' galfenolParams_Ms_pos.ne' _
    contDiffAt_const (differentiableAt_cubicAnisotropy _ _ (anisoAxis 0))]
  simp [InnerProductSpace.laplacian_const]

/-- Spatially inhomogeneous smooth helical unit-director field
$\bm{m}_{\mathrm{hel}}(x) = [\cos x_3, \sin x_3, 0]^T$ on $\mathbb{R}^3$. -/
def helicalUnitField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos (x 2)) (Real.sin (x 2)) 0
/-- Definitional unfolding of `helicalUnitField`. -/
theorem helicalUnitField_def (x : EuclideanSpace ℝ (Fin 3)) :
    helicalUnitField x = vec3 (Real.cos (x 2)) (Real.sin (x 2)) 0 := by rfl
/-- Zeroth coordinate of `helicalUnitField x`. -/
@[simp, grind =] theorem helicalUnitField_zero_apply (x : EuclideanSpace ℝ (Fin 3)) :
    helicalUnitField x 0 = Real.cos (x 2) := by rw [helicalUnitField_def, vec3_zero_apply]
/-- First coordinate of `helicalUnitField x`. -/
@[simp, grind =] theorem helicalUnitField_one_apply (x : EuclideanSpace ℝ (Fin 3)) :
    helicalUnitField x 1 = Real.sin (x 2) := by rw [helicalUnitField_def, vec3_one_apply]
/-- Second coordinate of `helicalUnitField x`. -/
@[simp, grind =] theorem helicalUnitField_two_apply (x : EuclideanSpace ℝ (Fin 3)) :
    helicalUnitField x 2 = 0 := by rw [helicalUnitField_def, vec3_two_apply]
/-- At every point $x \in \mathbb{R}^3$, `helicalUnitField x` lies on the unit sphere $S^2$. -/
@[simp, grind =] theorem norm_helicalUnitField (x : EuclideanSpace ℝ (Fin 3)) :
    ‖helicalUnitField x‖ = 1 := by
  rw [helicalUnitField_def, norm_vec3']; simp [Real.cos_sq_add_sin_sq]

/-- `helicalUnitField` is $C^\infty$-smooth (`ContDiff ℝ n`) for every smoothness order `n`. -/
theorem contDiff_helicalUnitField {n : WithTop ℕ∞} : ContDiff ℝ n helicalUnitField := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · change ContDiff ℝ n fun x ↦ helicalUnitField x 0; rw [funext helicalUnitField_zero_apply]
    exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · change ContDiff ℝ n fun x ↦ helicalUnitField x 1; rw [funext helicalUnitField_one_apply]
    exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · change ContDiff ℝ n fun x ↦ helicalUnitField x 2; rw [funext helicalUnitField_two_apply]
    exact contDiff_const

/-- Explicit deformation gradient matrix $\nabla \bm{m}_{\mathrm{hel}}(x)$ of `helicalUnitField`. -/
theorem deformationMatrix_helicalUnitField (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.deformationMatrix helicalUnitField x =
      Matrix.of ![![0, 0, -Real.sin (x 2)], ![0, 0, Real.cos (x 2)], ![0, 0, 0]] := by
  have hc0 := fderiv_comp_proj2 x (Real.hasDerivAt_cos (x 2))
  have hc1 := fderiv_comp_proj2 x (Real.hasDerivAt_sin (x 2))
  have hf : ∀ k j, Matrix.deformationMatrix helicalUnitField x k j =
      fderiv ℝ (fun y ↦ helicalUnitField y k) x (anisoAxis j) := fun k j ↦ by
    rw [deformationMatrix_apply_eq_fderiv]
    have hcomp : (fun y ↦ helicalUnitField y k) =
        (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ helicalUnitField := rfl
    rw [hcomp, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
      ((contDiff_helicalUnitField (n := 1)).contDiffAt.differentiableAt one_ne_zero),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
  ext i j; rw [hf i j]; fin_cases i
  · simp only [Fin.zero_eta, helicalUnitField_zero_apply, hc0]; fin_cases j <;> simp
  · simp only [Fin.mk_one, helicalUnitField_one_apply, hc1]; fin_cases j <;> simp
  · simp only [Fin.reduceFinMk, helicalUnitField_two_apply, fderiv_const_apply]
    fin_cases j <;> simp

/-- Exact vector Laplacian of `helicalUnitField`:
$\Delta \bm{m}_{\mathrm{hel}}(x) = -\bm{m}_{\mathrm{hel}}(x)$. -/
@[simp, grind =] theorem laplacian_helicalUnitField (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian helicalUnitField x = -helicalUnitField x := by
  rw [← tensorDivergence_deformationMatrix_eq_laplacian
    (contDiff_helicalUnitField (n := 2)).contDiffAt]
  have hd1 := fderiv_comp_proj2 x (Real.hasDerivAt_cos (x 2))
  have hd0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ -Real.sin (y 2)) x =
      -Real.cos (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
    fderiv_comp_proj2 x (Real.hasDerivAt_sin (x 2)).neg
  have hdef : ∀ y i j, Matrix.deformationMatrix helicalUnitField y i j =
      Matrix.of ![![0, 0, -Real.sin (y 2)], ![0, 0, Real.cos (y 2)], ![0, 0, 0]] i j :=
    fun y i j ↦ by rw [deformationMatrix_helicalUnitField]
  refine ext_fin_three ?_ ?_ ?_ <;>
    · rw [tensorDivergence_apply, Fin.sum_univ_three]; simp_rw [hdef]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      first | (rw [fderiv_const_apply, hd0]; simp)
            | (rw [fderiv_const_apply, hd1]; simp)
            | (rw [fderiv_const_apply]; simp)

/-- The Laplacian of `helicalUnitField` is nowhere zero on $\mathbb{R}^3$. -/
theorem laplacian_helicalUnitField_ne_zero (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian helicalUnitField x ≠ 0 := by
  rw [laplacian_helicalUnitField, neg_ne_zero]
  intro h0; have hn := norm_helicalUnitField x; rw [h0, norm_zero] at hn; norm_num at hn

private lemma helicalUnitField_at_zero : helicalUnitField 0 = anisoAxis 0 := by
  rw [helicalUnitField_def, anisoAxis_zero_eq_vec3]; simp

private lemma helical_counterexample_ne (lhs : EuclideanSpace ℝ (Fin 3))
    (hlhs : lhs 0 = -(2 * (1e-11 : ℝ) / galfenolParams.μ₀)) :
    (∀ x, ‖helicalUnitField x‖ = 1) ∧ ContDiff ℝ 2 helicalUnitField ∧
      Laplacian.laplacian helicalUnitField 0 = -helicalUnitField 0 ∧
      Laplacian.laplacian helicalUnitField 0 ≠ 0 ∧
      lhs ≠ printedEffectiveFieldRHS galfenolParams.μ₀ galfenolParams.Ms galfenolParams.Aexc
        (cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂)
        helicalUnitField (fun _ ↦ 0) 0 := by
  refine ⟨norm_helicalUnitField, contDiff_helicalUnitField, laplacian_helicalUnitField 0,
    laplacian_helicalUnitField_ne_zero 0, fun hEq ↦ ?_⟩
  have h0 := (congrArg (· 0) hEq).symm.trans hlhs
  simp only [printedEffectiveFieldRHS_apply, laplacian_helicalUnitField, helicalUnitField_at_zero,
    gradient_cubicAnisotropy_anisoAxis, PiLp.neg_apply, anisoAxis_apply, ↓reduceIte,
    PiLp.zero_apply, mul_neg, mul_one, mul_zero, add_zero, sub_zero, galfenolParams_Aexc,
    galfenolParams_Ms] at h0
  have hlt : 2 * (1e-11 : ℝ) / (galfenolParams.μ₀ * 1.432e6) < 2 * 1e-11 / galfenolParams.μ₀ := by
    rw [div_lt_div_iff₀ (mul_pos galfenolParams_μ₀_pos (by norm_num)) galfenolParams_μ₀_pos]
    nlinarith [galfenolParams_μ₀_pos]
  linarith

/-- Spatially inhomogeneous exchange-normalization counterexample witnessing that
`unnormalizedVariationalField` differs from `printedEffectiveFieldRHS` on `helicalUnitField`. -/
theorem unnormalizedVariationalField_ne_printed_helical :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let H0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    (∀ x, ‖helicalUnitField x‖ = 1) ∧ ContDiff ℝ 2 helicalUnitField ∧
      Laplacian.laplacian helicalUnitField 0 = -helicalUnitField 0 ∧
      Laplacian.laplacian helicalUnitField 0 ≠ 0 ∧
      unnormalizedVariationalField p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 0 ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 0 := by
  refine helical_counterexample_ne _ ?_
  rw [unnormalizedVariationalField_eq galfenolParams_μ₀_pos.ne' _ _
    (contDiff_helicalUnitField (n := 2)).contDiffAt
    (differentiableAt_cubicAnisotropy _ _ (helicalUnitField 0))]
  simp [laplacian_helicalUnitField, helicalUnitField_at_zero]

/-- Spatially inhomogeneous exchange-normalization counterexample witnessing that
`literalEffectiveFieldEq23` also differs from `printedEffectiveFieldRHS` on `helicalUnitField`.
-/
theorem literalEffectiveFieldEq23_ne_printed_helical :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let H0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    (∀ x, ‖helicalUnitField x‖ = 1) ∧ ContDiff ℝ 2 helicalUnitField ∧
      Laplacian.laplacian helicalUnitField 0 = -helicalUnitField 0 ∧
      Laplacian.laplacian helicalUnitField 0 ≠ 0 ∧
      literalEffectiveFieldEq23 p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 0 ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 0 := by
  refine helical_counterexample_ne _ ?_
  rw [literalEffectiveFieldEq23_eq galfenolParams_μ₀_pos.ne' galfenolParams_Ms_pos.ne' _
    (contDiff_helicalUnitField (n := 2)).contDiffAt
    (differentiableAt_cubicAnisotropy _ _ (helicalUnitField 0))]
  simp [laplacian_helicalUnitField, helicalUnitField_at_zero]

/-- Spatially inhomogeneous anisotropy-normalization counterexample witnessing that
`effectiveField` differs from `printedEffectiveFieldRHS` on `helicalUnitField` at
$x = [0, 0, \pi / 4]^T$. -/
theorem effectiveField_ne_printed_helical :
    let p := galfenolParams; let Hani := cubicAnisotropy p.K₁ p.K₂
    let H0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let x := vec3 0 0 (Real.pi / 4)
    (∀ y, ‖helicalUnitField y‖ = 1) ∧ ContDiff ℝ 2 helicalUnitField ∧
      Laplacian.laplacian helicalUnitField x = -helicalUnitField x ∧
      Laplacian.laplacian helicalUnitField x ≠ 0 ∧
      effectiveField p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 x ≠
        printedEffectiveFieldRHS p.μ₀ p.Ms p.Aexc Hani helicalUnitField H0 x := by
  dsimp only
  set x := vec3 0 0 (Real.pi / 4)
  refine ⟨norm_helicalUnitField, contDiff_helicalUnitField, laplacian_helicalUnitField x,
    laplacian_helicalUnitField_ne_zero x, fun hEq ↦ ?_⟩
  have h0 := congrArg (· 0) hEq
  rw [effectiveField_eq galfenolParams_μ₀_pos.ne' galfenolParams_Ms_pos.ne' _
    (contDiff_helicalUnitField (n := 2)).contDiffAt
    (differentiableAt_cubicAnisotropy _ _ (helicalUnitField x))] at h0
  simp only [printedEffectiveFieldRHS_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero] at h0
  have hgrad : gradient (cubicAnisotropy galfenolParams.K₁ galfenolParams.K₂)
      (helicalUnitField x) 0 = 1e4 * √2 := by
    rw [gradient_cubicAnisotropy, cubicAnisotropyGradVec_zero_apply, helicalUnitField_zero_apply,
      helicalUnitField_one_apply, helicalUnitField_two_apply]
    simp only [x, vec3_two_apply, Real.cos_pi_div_four, Real.sin_pi_div_four,
      galfenolParams_K₁, galfenolParams_K₂]
    have hsq : (√2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]
    ring
  rw [hgrad] at h0
  have hlt : galfenolParams.μ₀ < galfenolParams.μ₀ * galfenolParams.Ms := by
    rw [galfenolParams_Ms]; nlinarith [galfenolParams_μ₀_pos]
  linarith [mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt galfenolParams_μ₀_pos hlt)
    (by positivity : (0 : ℝ) < 1e4 * √2)]

end Papers.arxiv_2601_16122
