module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl J. Kreder III, "Universal Hermitian
   Projective Calculus for CH2", arXiv:2606.26129, https://arxiv.org/abs/2606.26129. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26129/README.md.
-/

public import Papers.arxiv_2606_26129.Defs
public import Papers.arxiv_2606_26129.BallKernelCalculus
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Complex.Arg
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Boundary Contact Calculus and the Heisenberg Boundary Chart

Formalizes Sections 15–16 (`Boundary contact calculus` and `Heisenberg boundary chart`) of
`arXiv:2606.26129` under standard Lean axioms:

- Boundary contact readout (`nullIncident`, `triplePhase`, `contactVolumeClass`), ball boundary
  defining contrast (`ballDefiningFn`, `ballLogContrast`), and boundary-tangent contrast criteria
  (`dirDeriv_ballLogContrast`, first- and second-order preservation).
- Differential-form pullback (`formPullback`), pointwise wedge (`formWedge`), and constant- and
  variable-weight contact-conformal top-degree scaling rules.
- Finite Heisenberg coordinates (`heisenbergToReal`, `realToHeisenberg`), standard contact form
  `heisenbergTheta` (`θ = dt + 2(x dy - y dx)` and `θ = 2 Im H(ds, s)`), boundary pair kernel
  `heisenbergKernel`, anti-complex conjugation (`coordConj`, `det_coordConj`, `heisenbergConj`),
  contact density (`dθ = 4 dx ∧ dy`, `θ ∧ dθ = 4 dt ∧ dx ∧ dy`), left translations, horizontal
  rotations, dilations, affine similarities, compactified invariants (`compactSiegelLift`,
  `compactHeisenbergSim`), and standard inversion (`heisenbergInv`, `compactHeisenbergInv`,
  `siegelSwap`, kernel/cross-ratio/triple-product laws, and contact weight `4 / D`).
-/

namespace Papers.arxiv_2606_26129

open scoped Topology InnerProductSpace

public section

/-! ### Section 15: Boundary contact calculus -/

section BoundaryContactReadout

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem complex_mul_star_self (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Null incidence relation `h(ξ, η) = 0` on boundary null lifts. -/
def nullIncident (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ξ η : V) : Prop := h ξ η = 0
@[simp] theorem nullIncident_iff (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ξ η : V) :
    nullIncident h ξ η ↔ h ξ η = 0 := by rfl
theorem nullIncident_smul_iff {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {ξ η : V} {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) : nullIncident h (a • ξ) (b • η) ↔ nullIncident h ξ η := by
  simp only [nullIncident_iff, LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul,
    mul_eq_zero, ha, false_or, map_eq_zero, hb]

/-- Cartan triple phase `arg(-h(ξ₁, ξ₂) h(ξ₂, ξ₃) h(ξ₃, ξ₁))`. -/
noncomputable def triplePhase (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ξ₁ ξ₂ ξ₃ : V) : ℝ :=
  Complex.arg (tripleProduct h ξ₁ ξ₂ ξ₃)
theorem triplePhase_def (h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ξ₁ ξ₂ ξ₃ : V) :
    triplePhase h ξ₁ ξ₂ ξ₃ = Complex.arg (tripleProduct h ξ₁ ξ₂ ξ₃) := by rfl
theorem triplePhase_smul_pos {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : V} {r : ℝ} (hr : 0 < r) :
    Complex.arg ((r : ℂ) * tripleProduct h ξ₁ ξ₂ ξ₃) = triplePhase h ξ₁ ξ₂ ξ₃ := by
  rw [triplePhase_def, Complex.arg_real_mul _ hr]
theorem triplePhase_smul {h : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {ξ₁ ξ₂ ξ₃ : V} {a₁ a₂ a₃ : ℂ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    triplePhase h (a₁ • ξ₁) (a₂ • ξ₂) (a₃ • ξ₃) = triplePhase h ξ₁ ξ₂ ξ₃ := by
  rw [triplePhase_def, tripleProduct_def]
  have hmul : -(h (a₁ • ξ₁) (a₂ • ξ₂) * h (a₂ • ξ₂) (a₃ • ξ₃) * h (a₃ • ξ₃) (a₁ • ξ₁)) =
      (((‖a₁‖ ^ 2 * ‖a₂‖ ^ 2 * ‖a₃‖ ^ 2 : ℝ) : ℂ)) * tripleProduct h ξ₁ ξ₂ ξ₃ := by
    rw [tripleProduct_def]; simp only [LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply,
      smul_eq_mul]; push_cast
    rw [← complex_mul_star_self a₁, ← complex_mul_star_self a₂, ← complex_mul_star_self a₃]
    simp only [Complex.star_def]; ring
  rw [hmul, Complex.arg_real_mul _ (by positivity), triplePhase_def]

/-- Positive-weight contact-volume class of a real 3-form on `ℝ³`. -/
def contactVolumeClass (ω : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :
    Set ((Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :=
  {η | ∃ c : (Fin 3 → ℝ) → ℝ, (∀ p, 0 < c p) ∧ ∀ p, η p = c p • ω p}
@[simp] theorem mem_contactVolumeClass_iff
    (ω η : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :
    η ∈ contactVolumeClass ω ↔
      ∃ c : (Fin 3 → ℝ) → ℝ, (∀ p, 0 < c p) ∧ ∀ p, η p = c p • ω p := by rfl
theorem self_mem_contactVolumeClass (ω : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ) :
    ω ∈ contactVolumeClass ω :=
  ⟨fun _ => 1, fun _ => one_pos, fun p => (one_smul ℝ (ω p)).symm⟩

end BoundaryContactReadout

section BoundaryContrast

/-- Boundary defining function `δ(z) = 1 - ‖z‖²` on `B² ⊂ ℂ²`. -/
noncomputable def ballDefiningFn (z : EuclideanSpace ℂ (Fin 2)) : ℝ := ballDiag z
theorem ballDefiningFn_eq_ballDiag (z : EuclideanSpace ℂ (Fin 2)) :
    ballDefiningFn z = ballDiag z := by rfl
theorem ballDefiningFn_def (z : EuclideanSpace ℂ (Fin 2)) :
    ballDefiningFn z = 1 - ‖z‖ ^ 2 := ballDiag_def z

/-- Boundary logarithmic contrast `Θ(z) = -(3 / 2) * log δ(z)` on `B² ⊂ ℂ²`. -/
noncomputable def ballLogContrast (z : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  -(3 / 2 : ℝ) * Real.log (ballDefiningFn z)
theorem ballLogContrast_def (z : EuclideanSpace ℂ (Fin 2)) :
    ballLogContrast z = -(3 / 2 : ℝ) * Real.log (ballDefiningFn z) := by rfl
theorem ballLogContrast_eq_logOverlapDiv {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) : ballLogContrast z = logOverlapDiv 3 z := by
  rw [ballLogContrast_def, ballDefiningFn_def, bergmanLogOverlapDiv_eq hz]

/-- Directional derivative `(X f)(z) = D f(z) (X(z))` of a real-valued function along a real
vector field `X`. -/
noncomputable def dirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (f : E → ℝ) (z : E) : ℝ := fderiv ℝ f z (X z)
theorem dirDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (f : E → ℝ) (z : E) : dirDeriv X f z = fderiv ℝ f z (X z) := by rfl

private noncomputable def coordReCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)
private noncomputable def coordImCLM (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ)

private theorem contDiff_ballDefiningFn : ContDiff ℝ 2 ballDefiningFn := by
  rw [show ballDefiningFn = fun z => 1 - ((coordReCLM 0 z) ^ 2 + (coordImCLM 0 z) ^ 2 +
      (coordReCLM 1 z) ^ 2 + (coordImCLM 1 z) ^ 2) by
    ext z; rw [ballDefiningFn_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hsq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hsq (z 0), hsq (z 1)]; simp [coordReCLM, coordImCLM]; ring]
  exact contDiff_const.sub (((((coordReCLM 0).contDiff.pow 2).add
    ((coordImCLM 0).contDiff.pow 2)).add ((coordReCLM 1).contDiff.pow 2)).add
    ((coordImCLM 1).contDiff.pow 2))

theorem differentiable_ballDefiningFn : Differentiable ℝ ballDefiningFn :=
  contDiff_ballDefiningFn.differentiable (by simp)
theorem differentiableAt_ballDefiningFn (z : EuclideanSpace ℂ (Fin 2)) :
    DifferentiableAt ℝ ballDefiningFn z := differentiable_ballDefiningFn z

theorem fderiv_ballLogContrast {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    fderiv ℝ ballLogContrast z =
      (-(3 / 2 : ℝ) * (ballDefiningFn z)⁻¹) • fderiv ℝ ballDefiningFn z := by
  have hlog := (differentiableAt_ballDefiningFn z).hasFDerivAt.log
    (ballDiag_pos_of_mem_ball hz).ne'
  change fderiv ℝ (fun w => -(3 / 2 : ℝ) * Real.log (ballDefiningFn w)) z = _
  rw [(hlog.const_mul (-(3 / 2 : ℝ))).fderiv, smul_smul]

/-- Boundary-tangent contrast differential identity:
`X Θ(z) = -(3 / 2) * (X δ(z)) / δ(z)` for `z ∈ B²`. -/
theorem dirDeriv_ballLogContrast (X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    dirDeriv X ballLogContrast z =
      -(3 / 2 : ℝ) * dirDeriv X ballDefiningFn z / ballDefiningFn z := by
  rw [dirDeriv_def, dirDeriv_def, fderiv_ballLogContrast hz, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Boundary-tangent contrast criterion: on `B²`, `X Θ(z) = 0 ↔ X δ(z) = 0`. -/
theorem dirDeriv_ballLogContrast_eq_zero_iff
    (X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    dirDeriv X ballLogContrast z = 0 ↔ dirDeriv X ballDefiningFn z = 0 := by
  rw [dirDeriv_ballLogContrast X hz, div_eq_zero_iff, mul_eq_zero]
  simp [ballDefiningFn_eq_ballDiag, (ballDiag_pos_of_mem_ball hz).ne']

/-- Tangency to level hypersurfaces of `δ`: on `B²`, `X Θ(z) = 0 ↔ X(z) ∈ ker(dδ_z)`. -/
theorem dirDeriv_ballLogContrast_eq_zero_iff_mem_ker
    (X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    dirDeriv X ballLogContrast z = 0 ↔
      X z ∈ LinearMap.ker (fderiv ℝ ballDefiningFn z).toLinearMap := by
  rw [dirDeriv_ballLogContrast_eq_zero_iff X hz, dirDeriv_def]; rfl

private theorem differentiableAt_dirDeriv_ballDefiningFn
    {X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {z : EuclideanSpace ℂ (Fin 2)} (hX : DifferentiableAt ℝ X z) :
    DifferentiableAt ℝ (dirDeriv X ballDefiningFn) z :=
  ((contDiff_ballDefiningFn.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable
    (by simp) z).clm_apply hX

/-- Along a point where `X δ(z) = 0`, any directional derivative `Y (X Θ)(z)` is proportional to
`Y (X δ)(z)` with factor `-(3 / 2) / δ(z)`. -/
theorem dirDeriv_dirDeriv_ballLogContrast
    {X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (Y : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1)
    (hX : DifferentiableAt ℝ X z) (htan : dirDeriv X ballDefiningFn z = 0) :
    dirDeriv Y (dirDeriv X ballLogContrast) z =
      -(3 / 2 : ℝ) * dirDeriv Y (dirDeriv X ballDefiningFn) z / ballDefiningFn z := by
  have hev : dirDeriv X ballLogContrast =ᶠ[𝓝 z]
      fun w => -(3 / 2 : ℝ) * (dirDeriv X ballDefiningFn w * (ballDefiningFn w)⁻¹) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [dirDeriv_ballLogContrast X hw, div_eq_mul_inv, mul_assoc]
  have hδ : ballDefiningFn z ≠ 0 := (ballDiag_pos_of_mem_ball hz).ne'
  have hinv := (hasDerivAt_inv hδ).comp_hasFDerivAt z
    (differentiableAt_ballDefiningFn z).hasFDerivAt
  have hmul := ((differentiableAt_dirDeriv_ballDefiningFn hX).hasFDerivAt.fun_mul hinv).const_mul
    (-(3 / 2 : ℝ))
  rw [dirDeriv_def, dirDeriv_def, hev.fderiv_eq]
  change (fderiv ℝ (fun w => -(3 / 2 : ℝ) *
    (dirDeriv X ballDefiningFn w * ((fun y => y⁻¹) ∘ ballDefiningFn) w)) z) (Y z) = _
  rw [hmul.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, htan, zero_smul, zero_add, smul_eq_mul,
    Function.comp_apply, div_eq_mul_inv]; ring

/-- First-order preservation criterion: along `X Θ(z) = 0`, `Y (X Θ)(z) = 0 ↔ Y (X δ)(z) = 0`. -/
theorem dirDeriv_dirDeriv_ballLogContrast_eq_zero_iff
    {X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (Y : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1)
    (hX : DifferentiableAt ℝ X z) (htan : dirDeriv X ballLogContrast z = 0) :
    dirDeriv Y (dirDeriv X ballLogContrast) z = 0 ↔
      dirDeriv Y (dirDeriv X ballDefiningFn) z = 0 := by
  rw [dirDeriv_dirDeriv_ballLogContrast Y hz hX
    ((dirDeriv_ballLogContrast_eq_zero_iff X hz).mp htan), div_eq_zero_iff, mul_eq_zero]
  simp [ballDefiningFn_eq_ballDiag, (ballDiag_pos_of_mem_ball hz).ne']

/-- Second-order flow contrast criterion: along `X Θ(z) = 0`, `X (X Θ)(z) = 0 ↔ X (X δ)(z) = 0`. -/
theorem dirDeriv_self_ballLogContrast_eq_zero_iff
    {X : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ Metric.ball 0 1)
    (hX : DifferentiableAt ℝ X z) (htan : dirDeriv X ballLogContrast z = 0) :
    dirDeriv X (dirDeriv X ballLogContrast) z = 0 ↔
      dirDeriv X (dirDeriv X ballDefiningFn) z = 0 :=
  dirDeriv_dirDeriv_ballLogContrast_eq_zero_iff X hz hX htan

end BoundaryContrast

/-! ### Differential-form pullback, wedge, and contact-conformal top-degree rule -/

section DifferentialFormCalculus

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Pullback `(φ* ω)_p = ω_{φ(p)} ∘ Dφ_p` of a real `k`-form `ω` along `φ`. -/
noncomputable def formPullback {k : ℕ} (φ : E → E')
    (ω : E' → E' [⋀^Fin k]→L[ℝ] ℝ) (p : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (ω (φ p)).compContinuousLinearMap (fderiv ℝ φ p)
theorem formPullback_def {k : ℕ} (φ : E → E') (ω : E' → E' [⋀^Fin k]→L[ℝ] ℝ) (p : E) :
    formPullback φ ω p = (ω (φ p)).compContinuousLinearMap (fderiv ℝ φ p) := by rfl
@[simp] theorem formPullback_apply {k : ℕ} (φ : E → E')
    (ω : E' → E' [⋀^Fin k]→L[ℝ] ℝ) (p : E) (v : Fin k → E) :
    formPullback φ ω p v = ω (φ p) (fun i => fderiv ℝ φ p (v i)) := by rfl

/-- Pointwise exterior (wedge) product `(ω ∧ η)_p = ω_p ∧ η_p` of real differential forms. -/
noncomputable def formWedge {k l : ℕ} (ω : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (η : E → E [⋀^Fin l]→L[ℝ] ℝ) (p : E) : E [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  (ω p).wedge (η p)
theorem formWedge_def {k l : ℕ} (ω : E → E [⋀^Fin k]→L[ℝ] ℝ)
    (η : E → E [⋀^Fin l]→L[ℝ] ℝ) (p : E) : formWedge ω η p = (ω p).wedge (η p) := by rfl

theorem formPullback_formWedge {k l : ℕ} (φ : E → E')
    (ω : E' → E' [⋀^Fin k]→L[ℝ] ℝ) (η : E' → E' [⋀^Fin l]→L[ℝ] ℝ) (p : E) :
    formPullback φ (formWedge ω η) p = formWedge (formPullback φ ω) (formPullback φ η) p := by
  rw [formPullback_def, formWedge_def, formWedge_def, formPullback_def, formPullback_def,
    ContinuousAlternatingMap.wedge_compContinuousLinearMap]
theorem extDeriv_formPullback {k : ℕ} {φ : E → E'} {ω : E' → E' [⋀^Fin k]→L[ℝ] ℝ} {p : E}
    (hω : DifferentiableAt ℝ ω (φ p)) (hφ : ContDiffAt ℝ 2 φ p) :
    extDeriv (formPullback φ ω) p = formPullback φ (extDeriv ω) p :=
  extDeriv_pullback hω hφ (by rw [minSmoothness_of_isRCLikeNormedField])
theorem wedge_self_one (α : E [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge α = 0 := by
  ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.wedge_apply_one_one]; change _ = (0 : ℝ); ring
theorem wedge_one_comm (α β : E [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge β = -(β.wedge α) := by
  ext v; simpa using ContinuousAlternatingMap.wedge_comm α β v
theorem wedge_one_wedge_self_one (α β : E [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge (α.wedge β) = 0 := by
  ext v; have h := ContinuousAlternatingMap.wedge_assoc α α β v; rw [wedge_self_one] at h
  have hz : ((0 : E [⋀^Fin 2]→L[ℝ] ℝ).wedge β) v = 0 := by
    rw [← zero_smul ℝ (α.wedge α), ContinuousAlternatingMap.wedge_smul_left, zero_smul]; rfl
  simpa [hz] using h.symm
theorem wedge_one_wedge_one_self (α β : E [⋀^Fin 1]→L[ℝ] ℝ) : α.wedge (β.wedge α) = 0 := by
  rw [wedge_one_comm β α, ← neg_one_smul ℝ (α.wedge β),
    ContinuousAlternatingMap.wedge_smul_right, wedge_one_wedge_self_one, smul_zero]
private theorem alternatizeUncurryFin_smulRight_eq_wedge
    (L : E →L[ℝ] ℝ) (α : E [⋀^Fin 1]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight α) =
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) L).wedge α := by
  ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have h0 (u : E) : (fun _ : Fin 1 => u) = ![u] := by ext i; fin_cases i; rfl
  rw [hv, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair,
    ContinuousAlternatingMap.wedge_apply_one_one]
  simp [h0, ContinuousAlternatingMap.ofSubsingleton_apply_apply]

/-- Constant-weight contact-conformal top-degree rule: if `φ* θ = w θ` and `φ* (dθ) = w dθ`,
then `φ* (θ ∧ dθ) = w² (θ ∧ dθ)`. -/
theorem formPullback_wedge_extDeriv_of_const_weight
    {φ : E → E'} {ω : E' → E' [⋀^Fin 1]→L[ℝ] ℝ} {η : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {p : E} {w : ℝ} (hθ : formPullback φ ω p = w • η p)
    (hdθ : formPullback φ (extDeriv ω) p = w • extDeriv η p) :
    formPullback φ (formWedge ω (extDeriv ω)) p = (w ^ 2) • formWedge η (extDeriv η) p := by
  rw [formPullback_formWedge, formWedge_def, hθ, hdθ, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_smul_right, smul_smul, sq, formWedge_def]

/-- Variable-weight contact-conformal top-degree rule: if `φ` is `C²` at `p`, `ω` is differentiable
at `p` and `φ p`, and `φ* ω = λ · ω` near `p` with `λ` differentiable at `p`, then
`φ* (ω ∧ dω)_p = λ(p)² (ω ∧ dω)_p`. -/
theorem formPullback_wedge_extDeriv_of_contactConformal
    {φ : E → E} {ω : E → E [⋀^Fin 1]→L[ℝ] ℝ} {lam : E → ℝ} {p : E}
    (hφ : ContDiffAt ℝ 2 φ p) (hωp : DifferentiableAt ℝ ω p)
    (hωφ : DifferentiableAt ℝ ω (φ p)) (hlam : DifferentiableAt ℝ lam p)
    (hpull : formPullback φ ω =ᶠ[𝓝 p] fun q => lam q • ω q) :
    formPullback φ (formWedge ω (extDeriv ω)) p = (lam p ^ 2) • formWedge ω (extDeriv ω) p := by
  have h2 : formPullback φ (extDeriv ω) p = lam p • extDeriv ω p +
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ lam p)).wedge
        (ω p) := by
    rw [← extDeriv_formPullback hωφ hφ, hpull.extDeriv_eq]
    change extDeriv (lam • ω) p = _
    rw [TauCeti.extDeriv_function_smul hlam hωp, alternatizeUncurryFin_smulRight_eq_wedge]
  rw [formPullback_formWedge, formWedge_def, hpull.self_of_nhds, h2,
    ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_add_right,
    ContinuousAlternatingMap.wedge_smul_right, wedge_one_wedge_one_self, add_zero, smul_smul, sq,
    formWedge_def]

end DifferentialFormCalculus

/-! ### Section 16: Heisenberg boundary chart, contact form, and pair kernel -/

section HeisenbergCoordinates

/-- Real coordinate equivalence `(ζ, t) ↦ (Re ζ, Im ζ, t)` between `ℂ × ℝ` and `ℝ³`. -/
noncomputable def heisenbergToReal : (ℂ × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![p.1.re, p.1.im, p.2]
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by cases p; ext <;> rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }

/-- Inverse equivalence `(x, y, t) ↦ (x + i y, t)` between `ℝ³` and `ℂ × ℝ`. -/
noncomputable def realToHeisenberg : (Fin 3 → ℝ) ≃L[ℝ] (ℂ × ℝ) := heisenbergToReal.symm

theorem heisenbergToReal_apply (p : ℂ × ℝ) : heisenbergToReal p = ![p.1.re, p.1.im, p.2] := by rfl
theorem realToHeisenberg_apply (v : Fin 3 → ℝ) : realToHeisenberg v = (⟨v 0, v 1⟩, v 2) := by rfl
@[simp] theorem heisenbergToReal_zero (p : ℂ × ℝ) : heisenbergToReal p 0 = p.1.re := by rfl
@[simp] theorem heisenbergToReal_one (p : ℂ × ℝ) : heisenbergToReal p 1 = p.1.im := by rfl
@[simp] theorem heisenbergToReal_two (p : ℂ × ℝ) : heisenbergToReal p 2 = p.2 := by rfl
@[simp] theorem realToHeisenberg_fst (v : Fin 3 → ℝ) : (realToHeisenberg v).1 = ⟨v 0, v 1⟩ := by rfl
@[simp] theorem realToHeisenberg_snd (v : Fin 3 → ℝ) : (realToHeisenberg v).2 = v 2 := by rfl
@[simp] theorem realToHeisenberg_heisenbergToReal (p : ℂ × ℝ) :
    realToHeisenberg (heisenbergToReal p) = p := heisenbergToReal.symm_apply_apply p
@[simp] theorem heisenbergToReal_realToHeisenberg (v : Fin 3 → ℝ) :
    heisenbergToReal (realToHeisenberg v) = v := heisenbergToReal.apply_symm_apply v

/-- Constant coordinate 1-form `dx` on `ℝ³`. -/
noncomputable def dx : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj 0)
/-- Constant coordinate 1-form `dy` on `ℝ³`. -/
noncomputable def dy : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj 1)
/-- Constant coordinate 1-form `dt` on `ℝ³`. -/
noncomputable def dt : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj 2)
@[simp] theorem dx_apply (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) : dx p v = v 0 0 := by rfl
@[simp] theorem dy_apply (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) : dy p v = v 0 1 := by rfl
@[simp] theorem dt_apply (p : Fin 3 → ℝ) (v : Fin 1 → Fin 3 → ℝ) : dt p v = v 0 2 := by rfl

/-- Standard Heisenberg contact 1-form `θ = dt + 2(x dy - y dx)` on `ℝ³`. -/
noncomputable def heisenbergTheta (p : Fin 3 → ℝ) : (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  dt p + (2 * p 0) • dy p - (2 * p 1) • dx p
theorem heisenbergTheta_def (p : Fin 3 → ℝ) :
    heisenbergTheta p = dt p + (2 * p 0) • dy p - (2 * p 1) • dx p := by rfl
@[simp] theorem heisenbergTheta_apply (p v : Fin 3 → ℝ) :
    heisenbergTheta p ![v] = v 2 + 2 * (p 0 * v 1 - p 1 * v 0) := by
  simp only [heisenbergTheta_def, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    dt_apply, dy_apply, dx_apply, Matrix.cons_val_zero]; ring
theorem differentiable_heisenbergTheta : Differentiable ℝ heisenbergTheta :=
  ((differentiable_const (dt 0)).add (((differentiable_const (2 : ℝ)).mul
    (differentiable_apply 0)).smul (differentiable_const (dy 0)))).sub
    (((differentiable_const (2 : ℝ)).mul (differentiable_apply 1)).smul
      (differentiable_const (dx 0)))
theorem differentiableAt_heisenbergTheta (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ heisenbergTheta p := differentiable_heisenbergTheta p

/-- Finite Siegel null lift expressed in real Heisenberg coordinates `(x, y, t)`. -/
noncomputable def siegelNullLiftReal (p : Fin 3 → ℝ) : Fin 3 → ℂ :=
  siegelNullLift (realToHeisenberg p).1 (realToHeisenberg p).2
theorem siegelNullLiftReal_def (p : Fin 3 → ℝ) :
    siegelNullLiftReal p = siegelNullLift (realToHeisenberg p).1 (realToHeisenberg p).2 := by rfl

private noncomputable def coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem norm_sq_realToHeisenberg (p : Fin 3 → ℝ) :
    ‖(realToHeisenberg p).1‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private theorem hasFDerivAt_siegelNullLiftReal_zero (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ => siegelNullLiftReal q 0)
      ((-(p 0) • (Complex.ofRealCLM.comp (coordProj 0)) -
        (p 1) • (Complex.ofRealCLM.comp (coordProj 1))) +
        ((Complex.I / 2) • (Complex.ofRealCLM.comp (coordProj 2)))) p := by
  have hp (i : Fin 3) := (coordProj i).hasFDerivAt (x := p)
  convert ((Complex.ofRealCLM.hasFDerivAt.comp p (((hp 0).pow 2).add ((hp 1).pow 2))).neg.add
    ((Complex.ofRealCLM.hasFDerivAt.comp p (hp 2)).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    using 1
  · ext q; rw [siegelNullLiftReal_def, siegelNullLift_zero, norm_sq_realToHeisenberg]
    change (-((q 0 ^ 2 + q 1 ^ 2 : ℝ) : ℂ) + Complex.I * (q 2 : ℂ)) / 2 = _
    simp [coordProj]; ring
  · ext v
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      coordProj, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      Complex.real_smul, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast; ring

private theorem hasFDerivAt_siegelNullLiftReal_one (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ => siegelNullLiftReal q 1)
      ((Complex.ofRealCLM.comp (coordProj 0)) +
        Complex.I • (Complex.ofRealCLM.comp (coordProj 1))) p := by
  convert (Complex.ofRealCLM.comp (coordProj 0)).hasFDerivAt.add
    ((Complex.ofRealCLM.comp (coordProj 1)).hasFDerivAt.const_mul Complex.I) using 1
  ext q; apply Complex.ext <;> simp [siegelNullLiftReal_def, coordProj]

private theorem hasFDerivAt_siegelNullLiftReal_two (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ => siegelNullLiftReal q 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℂ) p := by
  rw [show (fun q : Fin 3 → ℝ => siegelNullLiftReal q 2) = fun _ => 1 by
    ext q; simp [siegelNullLiftReal_def]]
  exact hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) p

theorem differentiableAt_siegelNullLiftReal (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ siegelNullLiftReal p := by
  rw [differentiableAt_pi]; intro i; fin_cases i
  · exact (hasFDerivAt_siegelNullLiftReal_zero p).differentiableAt
  · exact (hasFDerivAt_siegelNullLiftReal_one p).differentiableAt
  · exact (hasFDerivAt_siegelNullLiftReal_two p).differentiableAt

/-- Fundamental Siegel-form expression for the Heisenberg contact form:
`θ_p(v) = 2 Im H(d(ξ̂)_p(v), ξ̂(p))`. -/
theorem heisenbergTheta_eq_two_im_siegelForm (p v : Fin 3 → ℝ) :
    heisenbergTheta p ![v] =
      2 * (siegelForm (fderiv ℝ siegelNullLiftReal p v) (siegelNullLiftReal p)).im := by
  have hproj (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ)
    i).hasFDerivAt.comp p (differentiableAt_siegelNullLiftReal p).hasFDerivAt
  have hc0 : fderiv ℝ siegelNullLiftReal p v 0 =
      ((-(p 0 * v 0 + p 1 * v 1) : ℝ) : ℂ) + Complex.I * ((v 2 : ℝ) : ℂ) / 2 := by
    have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v)
      ((hproj 0).unique (hasFDerivAt_siegelNullLiftReal_zero p))
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, coordProj, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul] at hv
    rw [hv]; push_cast; ring
  have hc1 : fderiv ℝ siegelNullLiftReal p v 1 = ⟨v 0, v 1⟩ := by
    have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v)
      ((hproj 1).unique (hasFDerivAt_siegelNullLiftReal_one p))
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, coordProj, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul] at hv
    exact Complex.ext (by simpa using congrArg Complex.re hv)
      (by simpa using congrArg Complex.im hv)
  have hc2 : fderiv ℝ siegelNullLiftReal p v 2 = 0 := by
    simpa using congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v)
      ((hproj 2).unique (hasFDerivAt_siegelNullLiftReal_two p))
  rw [heisenbergTheta_apply, siegelForm_apply, hc0, hc1, hc2, siegelNullLiftReal_def,
    siegelNullLift_one, siegelNullLift_two, realToHeisenberg_apply]
  simp only [star_one, mul_one, zero_mul, add_zero, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_im, Complex.ofReal_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Boundary pair kernel `K(p, q) = H(ξ̂(p), ξ̂(q))` on the finite Heisenberg chart. -/
noncomputable def heisenbergKernel (p q : ℂ × ℝ) : ℂ :=
  siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2)
theorem heisenbergKernel_def (p q : ℂ × ℝ) :
    heisenbergKernel p q = siegelForm (siegelNullLift p.1 p.2) (siegelNullLift q.1 q.2) := by rfl
theorem heisenbergKernel_conj (p q : ℂ × ℝ) : star (heisenbergKernel p q) = heisenbergKernel q p :=
  siegelForm_hasSignature21.isHermitian.star_apply _ _

/-- First explicit formula for the Heisenberg boundary pair kernel. -/
theorem heisenbergKernel_eq (ζ η : ℂ) (t s : ℝ) :
    heisenbergKernel (ζ, t) (η, s) =
      ζ * star η - ((‖ζ‖ ^ 2 + ‖η‖ ^ 2 : ℝ) : ℂ) / 2 + Complex.I * ((t - s : ℝ) : ℂ) / 2 := by
  simp only [heisenbergKernel_def, siegelForm_apply, siegelNullLift_zero, siegelNullLift_one,
    siegelNullLift_two, star_one, mul_one, one_mul, star_div₀, star_add, star_neg, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, star_ofNat]
  push_cast; ring

/-- Second explicit formula showing horizontal separation and contact phase. -/
theorem heisenbergKernel_eq_norm_sub (ζ η : ℂ) (t s : ℝ) :
    heisenbergKernel (ζ, t) (η, s) =
      -(1 / 2 : ℂ) * (((‖ζ - η‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((t - s + 2 * (ζ * star η).im : ℝ) : ℂ)) := by
  rw [heisenbergKernel_eq]
  have hnorm : ‖ζ - η‖ ^ 2 = ‖ζ‖ ^ 2 + ‖η‖ ^ 2 - 2 * (ζ * star η).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm]; conv_lhs => rw [show ζ * star η = ((ζ * star η).re : ℂ) +
    Complex.I * ((ζ * star η).im : ℂ) by apply Complex.ext <;> simp]
  push_cast; ring

end HeisenbergCoordinates

/-! ### Proposition (Anti-complex conjugation character) -/

section AntiComplexConjugation

/-- Coordinatewise complex conjugation `C_m : ℂᵐ → ℂᵐ` as an `ℝ`-linear map. -/
def coordConj (m : ℕ) : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun z i := star (z i)
  map_add' z w := by ext i; simp
  map_smul' r z := by ext i; simp [Complex.real_smul]
@[simp] theorem coordConj_apply (m : ℕ) (z : Fin m → ℂ) (i : Fin m) :
    coordConj m z i = star (z i) := by rfl

private noncomputable def complexPiRealEquiv (m : ℕ) :
    (Fin m → ℂ) ≃ₗ[ℝ] (Fin m × Fin 2 → ℝ) where
  toFun z p := if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun f i := ⟨f (i, 0), f (i, 1)⟩
  map_add' z w := by ext ⟨i, j⟩; fin_cases j <;> simp
  map_smul' r z := by ext ⟨i, j⟩; fin_cases j <;> simp
  left_inv z := by ext i; apply Complex.ext <;> simp
  right_inv f := by ext ⟨i, j⟩; fin_cases j <;> simp

/-- As a real linear map on `ℝ^(2m)`, coordinatewise conjugation has determinant `(-1)^m`. -/
theorem det_coordConj (m : ℕ) : LinearMap.det (coordConj m) = (-1 : ℝ) ^ m := by
  let b : Module.Basis (Fin m × Fin 2) ℝ (Fin m → ℂ) :=
    Module.Basis.ofEquivFun (complexPiRealEquiv m)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (coordConj m) =
      Matrix.diagonal (fun p : Fin m × Fin 2 => if p.2 = 0 then (1 : ℝ) else -1) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, Module.Basis.ofEquivFun_repr_apply]
    have hbasis (a : Fin m × Fin 2) :
        complexPiRealEquiv m (b (k, l)) a = if a = (k, l) then 1 else 0 := by
      rw [← Module.Basis.ofEquivFun_repr_apply (complexPiRealEquiv m) (b (k, l)) a,
        b.repr_self, Finsupp.single_apply]; simp [eq_comm]
    have hre := hbasis (i, 0); have him := hbasis (i, 1)
    simp only [complexPiRealEquiv, LinearEquiv.coe_mk] at hre him ⊢
    fin_cases j <;> fin_cases l <;> by_cases hik : i = k <;> simp_all
  rw [hmat, Matrix.det_diagonal, Fintype.prod_prod_type]; simp [Fin.prod_univ_two]

private noncomputable def r3CLM (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ha : ∀ p q, f (p + q) = f p + f q) (hs : ∀ (r : ℝ) p, f (r • p) = r • f p) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := ha, map_smul' := hs }
private theorem r3CLM_apply (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (ha : ∀ p q, f (p + q) = f p + f q) (hs : ∀ (r : ℝ) p, f (r • p) = r • f p)
    (p : Fin 3 → ℝ) : r3CLM f ha hs p = f p := rfl

private theorem formPullback_heisenbergTheta_of_hasFDerivAt (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (w : ℝ) (hφ : ∀ p, HasFDerivAt φ L p)
    (hpt : ∀ p v, L v 2 + 2 * (φ p 0 * L v 1 - φ p 1 * L v 0) =
      w * (v 2 + 2 * (p 0 * v 1 - p 1 * v 0))) :
    formPullback φ heisenbergTheta = w • heisenbergTheta := by
  ext p v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, formPullback_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    show (fun i : Fin 1 => fderiv ℝ φ p (![v 0] i)) = ![L (v 0)] by
      ext i j; fin_cases i; rw [(hφ p).fderiv]; rfl,
    heisenbergTheta_apply, heisenbergTheta_apply]
  exact hpt p (v 0)

private theorem formPullback_extDeriv_theta_of_const {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hφ : ContDiff ℝ 2 φ) {w : ℝ} (hθ : formPullback φ heisenbergTheta = w • heisenbergTheta) :
    formPullback φ (extDeriv heisenbergTheta) = w • extDeriv heisenbergTheta := by
  ext p v; rw [← extDeriv_formPullback (differentiableAt_heisenbergTheta _) hφ.contDiffAt, hθ,
    extDeriv_smul, Pi.smul_apply]

private theorem formPullback_volume_of_const {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hφ : ContDiff ℝ 2 φ) {w : ℝ} (hθ : formPullback φ heisenbergTheta = w • heisenbergTheta) :
    formPullback φ (formWedge heisenbergTheta (extDeriv heisenbergTheta)) =
      (w ^ 2) • formWedge heisenbergTheta (extDeriv heisenbergTheta) := by
  ext p v
  have hd := formPullback_extDeriv_theta_of_const hφ hθ
  rw [formPullback_wedge_extDeriv_of_const_weight (by rw [hθ, Pi.smul_apply])
    (by rw [hd, Pi.smul_apply]), Pi.smul_apply]

/-- Finite Heisenberg anti-complex conjugation `κ(ζ, t) = (ζ*, -t)`. -/
def heisenbergConj (p : ℂ × ℝ) : ℂ × ℝ := (star p.1, -p.2)
@[simp] theorem heisenbergConj_apply (ζ : ℂ) (t : ℝ) : heisenbergConj (ζ, t) = (star ζ, -t) := by
  rfl

/-- Real-coordinate Heisenberg conjugation `κ(x, y, t) = (x, -y, -t)`. -/
def heisenbergConjReal (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 0, -p 1, -p 2]
theorem heisenbergConjReal_apply (p : Fin 3 → ℝ) : heisenbergConjReal p = ![p 0, -p 1, -p 2] := by
  rfl
@[simp] theorem heisenbergConjReal_zero (p : Fin 3 → ℝ) : heisenbergConjReal p 0 = p 0 := by rfl
@[simp] theorem heisenbergConjReal_one (p : Fin 3 → ℝ) : heisenbergConjReal p 1 = -p 1 := by rfl
@[simp] theorem heisenbergConjReal_two (p : Fin 3 → ℝ) : heisenbergConjReal p 2 = -p 2 := by rfl

theorem heisenbergToReal_heisenbergConj (p : ℂ × ℝ) :
    heisenbergToReal (heisenbergConj p) = heisenbergConjReal (heisenbergToReal p) := by
  ext i; fin_cases i <;> simp [heisenbergConj]

theorem siegelNullLift_heisenbergConj (ζ : ℂ) (t : ℝ) :
    siegelNullLift (star ζ) (-t) = fun i => star (siegelNullLift ζ t i) := by
  ext i; fin_cases i
  · change siegelNullLift (star ζ) (-t) 0 = star (siegelNullLift ζ t 0)
    simp only [siegelNullLift_zero, Complex.ofReal_neg, star_div₀, star_add, star_neg, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, star_ofNat]
    rw [show ‖(starRingEnd ℂ) ζ‖ = ‖ζ‖ from Complex.norm_conj ζ]; ring
  · change siegelNullLift (star ζ) (-t) 1 = star (siegelNullLift ζ t 1); simp
  · change siegelNullLift (star ζ) (-t) 2 = star (siegelNullLift ζ t 2); simp

theorem siegelForm_star (Z W : Fin 3 → ℂ) :
    siegelForm (fun i => star (Z i)) (fun i => star (W i)) = star (siegelForm Z W) := by
  simp only [siegelForm_apply, star_add, star_mul, star_star]; ring

theorem heisenbergKernel_heisenbergConj (p q : ℂ × ℝ) :
    heisenbergKernel (heisenbergConj p) (heisenbergConj q) = star (heisenbergKernel p q) := by
  rcases p with ⟨ζ, t⟩; rcases q with ⟨η, s⟩
  rw [heisenbergKernel_def, heisenbergKernel_def, heisenbergConj_apply, heisenbergConj_apply,
    siegelNullLift_heisenbergConj, siegelNullLift_heisenbergConj, siegelForm_star]

private noncomputable def heisenbergConjCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  r3CLM heisenbergConjReal (fun p q => by ext i; fin_cases i <;> simp <;> ring)
    (fun r p => by ext i; fin_cases i <;> simp [mul_neg])

theorem formPullback_heisenbergConj_theta :
    formPullback heisenbergConjReal heisenbergTheta = -heisenbergTheta := by
  ext p v
  simpa using congrArg (fun α => α p v) (formPullback_heisenbergTheta_of_hasFDerivAt
    heisenbergConjReal heisenbergConjCLM (-1 : ℝ) (fun _ => heisenbergConjCLM.hasFDerivAt)
    fun q u => by simp [heisenbergConjCLM, r3CLM_apply]; ring)
theorem formPullback_heisenbergConj_extDeriv_theta :
    formPullback heisenbergConjReal (extDeriv heisenbergTheta) = -extDeriv heisenbergTheta := by
  have h := formPullback_extDeriv_theta_of_const (φ := heisenbergConjReal)
    heisenbergConjCLM.contDiff (by rw [formPullback_heisenbergConj_theta, ← neg_one_smul ℝ])
  rwa [neg_one_smul ℝ] at h
theorem formPullback_heisenbergConj_volume :
    formPullback heisenbergConjReal (formWedge heisenbergTheta (extDeriv heisenbergTheta)) =
      formWedge heisenbergTheta (extDeriv heisenbergTheta) := by
  have h := formPullback_volume_of_const (φ := heisenbergConjReal) heisenbergConjCLM.contDiff
    (by rw [formPullback_heisenbergConj_theta, ← neg_one_smul ℝ])
  simpa [show ((-1 : ℝ) ^ 2) = 1 by norm_num] using h

end AntiComplexConjugation

/-! ### Proposition (Finite Heisenberg contact density) -/

section ContactDensity

/-- Exterior derivative of the standard Heisenberg contact form: `dθ = 4 dx ∧ dy`. -/
theorem extDeriv_heisenbergTheta (p : Fin 3 → ℝ) :
    extDeriv heisenbergTheta p = (4 : ℝ) • (dx p).wedge (dy p) := by
  ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hf (u : Fin 3 → ℝ) : fderiv ℝ (fun q => heisenbergTheta q fun _ => u) p =
      (2 * u 1) • coordProj 0 - (2 * u 0) • coordProj 1 := by
    have hfull : HasFDerivAt (fun q : Fin 3 → ℝ => heisenbergTheta q fun _ => u)
        ((2 * u 1) • coordProj 0 - (2 * u 0) • coordProj 1) p := by
      convert ((hasFDerivAt_const (u 2) p).add ((coordProj 0).hasFDerivAt.const_mul (2 * u 1))).sub
        ((coordProj 1).hasFDerivAt.const_mul (2 * u 0)) using 1
      · ext q; rw [show (fun _ : Fin 1 => u) = ![u] by ext i; fin_cases i; rfl,
          heisenbergTheta_apply]; simp [coordProj]; ring
      · simp
    exact hfull.fderiv
  rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt (differentiableAt_heisenbergTheta p),
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.wedge_apply_one_one,
    dx_apply, dy_apply, dx_apply, dy_apply, hf (v 1), hf (v 0)]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, coordProj,
    ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, smul_eq_mul]; ring

/-- Contact volume density on the finite Heisenberg chart: `θ ∧ dθ = 4 dt ∧ dx ∧ dy`. -/
theorem heisenbergContactVolume (p : Fin 3 → ℝ) :
    formWedge heisenbergTheta (extDeriv heisenbergTheta) p =
      (4 : ℝ) • (dt p).wedge ((dx p).wedge (dy p)) := by
  rw [formWedge_def, extDeriv_heisenbergTheta, heisenbergTheta_def,
    ContinuousAlternatingMap.wedge_smul_right, sub_eq_add_neg,
    ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left, ← neg_smul (2 * p 1) (dx p),
    ContinuousAlternatingMap.wedge_smul_left, wedge_one_wedge_one_self (dy p) (dx p),
    wedge_one_wedge_self_one (dx p) (dy p), smul_zero, smul_zero, add_zero, add_zero]

end ContactDensity

/-! ### Propositions (Left translation, horizontal rotation, and dilation) -/

section HeisenbergAffineGroup

/-- Finite Heisenberg left translation `L_g(p) = g · p`. -/
def heisenbergLeftMul (g p : ℂ × ℝ) : ℂ × ℝ :=
  (g.1 + p.1, g.2 + p.2 + 2 * (g.1.im * p.1.re - g.1.re * p.1.im))
@[simp] theorem heisenbergLeftMul_apply (g p : ℂ × ℝ) : heisenbergLeftMul g p =
    (g.1 + p.1, g.2 + p.2 + 2 * (g.1.im * p.1.re - g.1.re * p.1.im)) := by rfl

/-- Heisenberg group inverse `g⁻¹ = (-ζ, -t)`. -/
def heisenbergNeg (g : ℂ × ℝ) : ℂ × ℝ := (-g.1, -g.2)
@[simp] theorem heisenbergNeg_apply (g : ℂ × ℝ) : heisenbergNeg g = (-g.1, -g.2) := by rfl
theorem heisenbergLeftMul_zero_left (p : ℂ × ℝ) : heisenbergLeftMul (0, 0) p = p := by
  rcases p with ⟨ζ, t⟩; ext <;> simp [heisenbergLeftMul]
theorem heisenbergLeftMul_zero_right (p : ℂ × ℝ) : heisenbergLeftMul p (0, 0) = p := by
  rcases p with ⟨ζ, t⟩; ext <;> simp [heisenbergLeftMul]
theorem heisenbergLeftMul_assoc (g h p : ℂ × ℝ) :
    heisenbergLeftMul (heisenbergLeftMul g h) p = heisenbergLeftMul g (heisenbergLeftMul h p) :=
  Prod.ext (add_assoc _ _ _)
    (by simp only [heisenbergLeftMul, Complex.add_re, Complex.add_im]; ring)
theorem heisenbergLeftMul_neg_left (g : ℂ × ℝ) : heisenbergLeftMul (heisenbergNeg g) g = (0, 0) :=
  Prod.ext (neg_add_cancel _)
    (by simp only [heisenbergLeftMul, heisenbergNeg, Complex.neg_re, Complex.neg_im]; ring)
theorem heisenbergLeftMul_neg_right (g : ℂ × ℝ) : heisenbergLeftMul g (heisenbergNeg g) = (0, 0) :=
  Prod.ext (add_neg_cancel _)
    (by simp only [heisenbergLeftMul, heisenbergNeg, Complex.neg_re, Complex.neg_im]; ring)

/-- Real-coordinate Heisenberg left translation. -/
def heisenbergLeftMulReal (g p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![g 0 + p 0, g 1 + p 1, g 2 + p 2 + 2 * (g 1 * p 0 - g 0 * p 1)]
theorem heisenbergLeftMulReal_apply (g p : Fin 3 → ℝ) : heisenbergLeftMulReal g p =
    ![g 0 + p 0, g 1 + p 1, g 2 + p 2 + 2 * (g 1 * p 0 - g 0 * p 1)] := by rfl
@[simp] theorem heisenbergLeftMulReal_zero (g p : Fin 3 → ℝ) :
    heisenbergLeftMulReal g p 0 = g 0 + p 0 := by rfl
@[simp] theorem heisenbergLeftMulReal_one (g p : Fin 3 → ℝ) :
    heisenbergLeftMulReal g p 1 = g 1 + p 1 := by rfl
@[simp] theorem heisenbergLeftMulReal_two (g p : Fin 3 → ℝ) :
    heisenbergLeftMulReal g p 2 = g 2 + p 2 + 2 * (g 1 * p 0 - g 0 * p 1) := by rfl
theorem heisenbergToReal_heisenbergLeftMul (g p : ℂ × ℝ) :
    heisenbergToReal (heisenbergLeftMul g p) =
      heisenbergLeftMulReal (heisenbergToReal g) (heisenbergToReal p) := by
  ext i; fin_cases i <;> simp [heisenbergLeftMul]

private noncomputable def heisenbergLeftMulDerivCLM (g : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  r3CLM (fun v => ![v 0, v 1, v 2 + 2 * (g 1 * v 0 - g 0 * v 1)])
    (fun v w => by ext i; fin_cases i <;> simp; ring)
    (fun r v => by ext i; fin_cases i <;> simp; ring)
private theorem heisenbergLeftMulReal_eq_affine (g : Fin 3 → ℝ) :
    heisenbergLeftMulReal g = fun q => g + heisenbergLeftMulDerivCLM g q := by
  ext q i; fin_cases i <;> simp [heisenbergLeftMulDerivCLM, r3CLM_apply]; ring
private theorem contDiff_heisenbergLeftMulReal (g : Fin 3 → ℝ) :
    ContDiff ℝ 2 (heisenbergLeftMulReal g) := by
  rw [heisenbergLeftMulReal_eq_affine]
  exact contDiff_const.add (heisenbergLeftMulDerivCLM g).contDiff
private theorem hasFDerivAt_heisenbergLeftMulReal (g p : Fin 3 → ℝ) :
    HasFDerivAt (heisenbergLeftMulReal g) (heisenbergLeftMulDerivCLM g) p := by
  rw [heisenbergLeftMulReal_eq_affine]
  simpa using (hasFDerivAt_const g p).add (heisenbergLeftMulDerivCLM g).hasFDerivAt

/-- Finite Heisenberg left translations preserve the standard contact form `θ`. -/
theorem formPullback_heisenbergLeftMul_theta (g : Fin 3 → ℝ) :
    formPullback (heisenbergLeftMulReal g) heisenbergTheta = heisenbergTheta := by
  have h := formPullback_heisenbergTheta_of_hasFDerivAt (heisenbergLeftMulReal g)
    (heisenbergLeftMulDerivCLM g) 1 (hasFDerivAt_heisenbergLeftMulReal g) fun p v => by
      simp [heisenbergLeftMulDerivCLM, r3CLM_apply]; ring
  rwa [one_smul] at h
theorem formPullback_heisenbergLeftMul_extDeriv_theta (g : Fin 3 → ℝ) :
    formPullback (heisenbergLeftMulReal g) (extDeriv heisenbergTheta) =
      extDeriv heisenbergTheta := by
  simpa using formPullback_extDeriv_theta_of_const (contDiff_heisenbergLeftMulReal g)
    (by rw [formPullback_heisenbergLeftMul_theta g, one_smul] :
      formPullback (heisenbergLeftMulReal g) heisenbergTheta = (1 : ℝ) • heisenbergTheta)
theorem formPullback_heisenbergLeftMul_volume (g : Fin 3 → ℝ) :
    formPullback (heisenbergLeftMulReal g) (formWedge heisenbergTheta (extDeriv heisenbergTheta)) =
      formWedge heisenbergTheta (extDeriv heisenbergTheta) := by
  simpa using formPullback_volume_of_const (contDiff_heisenbergLeftMulReal g)
    (by rw [formPullback_heisenbergLeftMul_theta g, one_smul] :
      formPullback (heisenbergLeftMulReal g) heisenbergTheta = (1 : ℝ) • heisenbergTheta)

theorem heisenbergKernel_leftMul (g p q : ℂ × ℝ) :
    heisenbergKernel (heisenbergLeftMul g p) (heisenbergLeftMul g q) = heisenbergKernel p q := by
  rcases g with ⟨α, c⟩; rcases p with ⟨ζ, t⟩; rcases q with ⟨η, s⟩
  rw [heisenbergLeftMul_apply, heisenbergLeftMul_apply, heisenbergKernel_eq_norm_sub,
    heisenbergKernel_eq_norm_sub, show (α + ζ) - (α + η) = ζ - η by ring,
    show (c + t + 2 * (α.im * ζ.re - α.re * ζ.im)) - (c + s + 2 * (α.im * η.re - α.re * η.im)) +
      2 * ((α + ζ) * star (α + η)).im = t - s + 2 * (ζ * star η).im by
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]; ring]

/-- Horizontal rotation `R_{c,s}(x + iy, t) = ((cx - sy) + i(sx + cy), t)`. -/
def heisenbergRot (c s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨c * p.1.re - s * p.1.im, s * p.1.re + c * p.1.im⟩, p.2)
@[simp] theorem heisenbergRot_apply (c s : ℝ) (p : ℂ × ℝ) :
    heisenbergRot c s p = (⟨c * p.1.re - s * p.1.im, s * p.1.re + c * p.1.im⟩, p.2) := by rfl
theorem heisenbergRot_fst_eq (c s : ℝ) (p : ℂ × ℝ) :
    (heisenbergRot c s p).1 = (⟨c, s⟩ : ℂ) * p.1 := by
  apply Complex.ext <;> simp [heisenbergRot]; ring

/-- Real-coordinate horizontal rotation `R_{c,s}(x, y, t) = (cx - sy, sx + cy, t)`. -/
def heisenbergRotReal (c s : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c * p 0 - s * p 1, s * p 0 + c * p 1, p 2]
theorem heisenbergRotReal_apply (c s : ℝ) (p : Fin 3 → ℝ) :
    heisenbergRotReal c s p = ![c * p 0 - s * p 1, s * p 0 + c * p 1, p 2] := by rfl
@[simp] theorem heisenbergRotReal_zero (c s : ℝ) (p : Fin 3 → ℝ) :
    heisenbergRotReal c s p 0 = c * p 0 - s * p 1 := by rfl
@[simp] theorem heisenbergRotReal_one (c s : ℝ) (p : Fin 3 → ℝ) :
    heisenbergRotReal c s p 1 = s * p 0 + c * p 1 := by rfl
@[simp] theorem heisenbergRotReal_two (c s : ℝ) (p : Fin 3 → ℝ) :
    heisenbergRotReal c s p 2 = p 2 := by rfl
theorem heisenbergToReal_heisenbergRot (c s : ℝ) (p : ℂ × ℝ) :
    heisenbergToReal (heisenbergRot c s p) = heisenbergRotReal c s (heisenbergToReal p) := by
  ext i; fin_cases i <;> simp [heisenbergRot]
theorem heisenbergRot_comp (c₁ s₁ c₂ s₂ : ℝ) (p : ℂ × ℝ) :
    heisenbergRot c₁ s₁ (heisenbergRot c₂ s₂ p) =
      heisenbergRot (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) p :=
  Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) rfl
theorem heisenbergRot_leftMul {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (g p : ℂ × ℝ) :
    heisenbergRot c s (heisenbergLeftMul g p) =
      heisenbergLeftMul (heisenbergRot c s g) (heisenbergRot c s p) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [heisenbergRot_apply, heisenbergLeftMul_apply, Complex.add_re, Complex.add_im]; ring
  · simp only [heisenbergRot_apply, heisenbergLeftMul_apply, Complex.add_re, Complex.add_im]; ring
  · simp only [heisenbergRot_apply, heisenbergLeftMul_apply]
    linear_combination -2 * (g.1.im * p.1.re - g.1.re * p.1.im) * hc

private noncomputable def heisenbergRotCLM (c s : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  r3CLM (heisenbergRotReal c s) (fun p q => by ext i; fin_cases i <;> simp <;> ring)
    (fun r p => by ext i; fin_cases i <;> simp <;> ring)
private theorem hasFDerivAt_heisenbergRotReal (c s : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (heisenbergRotReal c s) (heisenbergRotCLM c s) p :=
  (heisenbergRotCLM c s).hasFDerivAt

/-- Unit horizontal rotations preserve the standard Heisenberg contact form `θ`. -/
theorem formPullback_heisenbergRot_theta {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    formPullback (heisenbergRotReal c s) heisenbergTheta = heisenbergTheta := by
  have h := formPullback_heisenbergTheta_of_hasFDerivAt (heisenbergRotReal c s)
    (heisenbergRotCLM c s) 1 (fun _ => (heisenbergRotCLM c s).hasFDerivAt) fun p v => by
      simp [heisenbergRotCLM, r3CLM_apply]; linear_combination (p 0 * v 1 - p 1 * v 0) * hc
  rwa [one_smul] at h
theorem formPullback_heisenbergRot_extDeriv_theta {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    formPullback (heisenbergRotReal c s) (extDeriv heisenbergTheta) =
      extDeriv heisenbergTheta := by
  simpa using formPullback_extDeriv_theta_of_const (φ := heisenbergRotReal c s)
    (heisenbergRotCLM c s).contDiff
    (by rw [formPullback_heisenbergRot_theta hc, one_smul] :
      formPullback (heisenbergRotReal c s) heisenbergTheta = (1 : ℝ) • heisenbergTheta)
theorem formPullback_heisenbergRot_volume {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) :
    formPullback (heisenbergRotReal c s) (formWedge heisenbergTheta (extDeriv heisenbergTheta)) =
      formWedge heisenbergTheta (extDeriv heisenbergTheta) := by
  simpa using formPullback_volume_of_const (φ := heisenbergRotReal c s)
    (heisenbergRotCLM c s).contDiff
    (by rw [formPullback_heisenbergRot_theta hc, one_smul] :
      formPullback (heisenbergRotReal c s) heisenbergTheta = (1 : ℝ) • heisenbergTheta)

theorem heisenbergKernel_rot {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (p q : ℂ × ℝ) :
    heisenbergKernel (heisenbergRot c s p) (heisenbergRot c s q) = heisenbergKernel p q := by
  rcases p with ⟨ζ, t⟩; rcases q with ⟨η, u⟩
  rw [show heisenbergRot c s (ζ, t) = ((⟨c, s⟩ : ℂ) * ζ, t) from
        Prod.ext (heisenbergRot_fst_eq c s (ζ, t)) rfl,
    show heisenbergRot c s (η, u) = ((⟨c, s⟩ : ℂ) * η, u) from
        Prod.ext (heisenbergRot_fst_eq c s (η, u)) rfl,
    heisenbergKernel_eq, heisenbergKernel_eq]
  have hu : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  have hus : (⟨c, s⟩ : ℂ) * star (⟨c, s⟩ : ℂ) = 1 := by
    rw [complex_mul_star_self, ← Complex.ofReal_pow, hu, Complex.ofReal_one]
  have hnorm (z : ℂ) : ‖(⟨c, s⟩ : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_mul, mul_pow, hu, one_mul]
  rw [star_mul, show ((⟨c, s⟩ : ℂ) * ζ) * (star η * star (⟨c, s⟩ : ℂ)) =
    ((⟨c, s⟩ : ℂ) * star (⟨c, s⟩ : ℂ)) * (ζ * star η) by ring, hus, one_mul, hnorm ζ, hnorm η]

/-- Heisenberg parabolic dilation `δ_r(ζ, t) = (r ζ, r² t)`. -/
def heisenbergDil (r : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := ((r : ℂ) * p.1, r ^ 2 * p.2)
@[simp] theorem heisenbergDil_apply (r : ℝ) (p : ℂ × ℝ) :
    heisenbergDil r p = ((r : ℂ) * p.1, r ^ 2 * p.2) := by rfl

/-- Real-coordinate Heisenberg dilation `δ_r(x, y, t) = (rx, ry, r² t)`. -/
def heisenbergDilReal (r : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![r * p 0, r * p 1, r ^ 2 * p 2]
theorem heisenbergDilReal_apply (r : ℝ) (p : Fin 3 → ℝ) :
    heisenbergDilReal r p = ![r * p 0, r * p 1, r ^ 2 * p 2] := by rfl
@[simp] theorem heisenbergDilReal_zero (r : ℝ) (p : Fin 3 → ℝ) :
    heisenbergDilReal r p 0 = r * p 0 := by rfl
@[simp] theorem heisenbergDilReal_one (r : ℝ) (p : Fin 3 → ℝ) :
    heisenbergDilReal r p 1 = r * p 1 := by rfl
@[simp] theorem heisenbergDilReal_two (r : ℝ) (p : Fin 3 → ℝ) :
    heisenbergDilReal r p 2 = r ^ 2 * p 2 := by rfl
theorem heisenbergToReal_heisenbergDil (r : ℝ) (p : ℂ × ℝ) :
    heisenbergToReal (heisenbergDil r p) = heisenbergDilReal r (heisenbergToReal p) := by
  ext i; fin_cases i <;> simp [heisenbergDil]
theorem heisenbergDil_comp (r₁ r₂ : ℝ) (p : ℂ × ℝ) :
    heisenbergDil r₁ (heisenbergDil r₂ p) = heisenbergDil (r₁ * r₂) p :=
  Prod.ext (by simp [heisenbergDil]; ring) (by simp [heisenbergDil]; ring)
theorem heisenbergDil_leftMul (r : ℝ) (g p : ℂ × ℝ) :
    heisenbergDil r (heisenbergLeftMul g p) =
      heisenbergLeftMul (heisenbergDil r g) (heisenbergDil r p) :=
  Prod.ext (by simp [heisenbergDil, heisenbergLeftMul]; ring)
    (by simp [heisenbergDil, heisenbergLeftMul]; ring)
theorem heisenbergRot_dil_comm (c s r : ℝ) (p : ℂ × ℝ) :
    heisenbergRot c s (heisenbergDil r p) = heisenbergDil r (heisenbergRot c s p) :=
  Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) rfl

private noncomputable def heisenbergDilCLM (r : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  r3CLM (heisenbergDilReal r) (fun p q => by ext i; fin_cases i <;> simp <;> ring)
    (fun a p => by ext i; fin_cases i <;> simp <;> ring)
private theorem hasFDerivAt_heisenbergDilReal (r : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (heisenbergDilReal r) (heisenbergDilCLM r) p := (heisenbergDilCLM r).hasFDerivAt

/-- Heisenberg dilation scales the standard contact form by `r²`. -/
theorem formPullback_heisenbergDil_theta (r : ℝ) (p : Fin 3 → ℝ) :
    formPullback (heisenbergDilReal r) heisenbergTheta p = (r ^ 2) • heisenbergTheta p :=
  congrFun (formPullback_heisenbergTheta_of_hasFDerivAt (heisenbergDilReal r) (heisenbergDilCLM r)
    (r ^ 2) (fun _ => (heisenbergDilCLM r).hasFDerivAt) fun q v => by
      simp [heisenbergDilCLM, r3CLM_apply]; ring) p
theorem formPullback_heisenbergDil_extDeriv_theta (r : ℝ) (p : Fin 3 → ℝ) :
    formPullback (heisenbergDilReal r) (extDeriv heisenbergTheta) p =
      (r ^ 2) • extDeriv heisenbergTheta p :=
  congrFun (formPullback_extDeriv_theta_of_const (φ := heisenbergDilReal r)
    (heisenbergDilCLM r).contDiff (by ext q v; rw [formPullback_heisenbergDil_theta]; rfl)) p
theorem formPullback_heisenbergDil_volume (r : ℝ) (p : Fin 3 → ℝ) :
    formPullback (heisenbergDilReal r) (formWedge heisenbergTheta (extDeriv heisenbergTheta)) p =
      (r ^ 4) • formWedge heisenbergTheta (extDeriv heisenbergTheta) p := by
  have h := congrFun (formPullback_volume_of_const (φ := heisenbergDilReal r)
    (heisenbergDilCLM r).contDiff (by ext q v; rw [formPullback_heisenbergDil_theta]; rfl)) p
  simpa [show (r ^ 2) ^ 2 = r ^ 4 by ring] using h

theorem heisenbergKernel_dil (r : ℝ) (p q : ℂ × ℝ) :
    heisenbergKernel (heisenbergDil r p) (heisenbergDil r q) =
      ((r ^ 2 : ℝ) : ℂ) * heisenbergKernel p q := by
  rcases p with ⟨ζ, t⟩; rcases q with ⟨η, s⟩
  rw [heisenbergDil_apply, heisenbergDil_apply, heisenbergKernel_eq, heisenbergKernel_eq]
  have hnorm (z : ℂ) : ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm ζ, hnorm η, star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring

end HeisenbergAffineGroup

/-! ### Finite and compactified Heisenberg similarities -/

section HeisenbergSimilarities

/-- Finite Heisenberg affine similarity `S_{g,c,s,r}(p) = L_g (R_{c,s} (δ_r p))`. -/
def heisenbergSim (g : ℂ × ℝ) (c s r : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  heisenbergLeftMul g (heisenbergRot c s (heisenbergDil r p))
theorem heisenbergSim_def (g : ℂ × ℝ) (c s r : ℝ) (p : ℂ × ℝ) :
    heisenbergSim g c s r p = heisenbergLeftMul g (heisenbergRot c s (heisenbergDil r p)) := by
  rfl

/-- Real-coordinate finite Heisenberg affine similarity. -/
def heisenbergSimReal (g : Fin 3 → ℝ) (c s r : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  heisenbergLeftMulReal g (heisenbergRotReal c s (heisenbergDilReal r p))
theorem heisenbergToReal_heisenbergSim (g : ℂ × ℝ) (c s r : ℝ) (p : ℂ × ℝ) :
    heisenbergToReal (heisenbergSim g c s r p) =
      heisenbergSimReal (heisenbergToReal g) c s r (heisenbergToReal p) := by
  rw [heisenbergSim_def, heisenbergSimReal, heisenbergToReal_heisenbergLeftMul,
    heisenbergToReal_heisenbergRot, heisenbergToReal_heisenbergDil]

/-- Composition law for finite Heisenberg similarities. -/
theorem heisenbergSim_comp {g₁ g₂ : ℂ × ℝ} {c₁ s₁ c₂ s₂ r₁ r₂ : ℝ}
    (hc₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (p : ℂ × ℝ) :
    heisenbergSim g₁ c₁ s₁ r₁ (heisenbergSim g₂ c₂ s₂ r₂ p) =
      heisenbergSim (heisenbergLeftMul g₁ (heisenbergRot c₁ s₁ (heisenbergDil r₁ g₂)))
        (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) (r₁ * r₂) p := by
  rw [heisenbergSim_def, heisenbergSim_def, heisenbergSim_def, heisenbergDil_leftMul,
    heisenbergRot_leftMul hc₁, ← heisenbergLeftMul_assoc, ← heisenbergRot_dil_comm,
    heisenbergRot_comp, heisenbergDil_comp]

theorem formPullback_heisenbergSim_theta (g : Fin 3 → ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) (p : Fin 3 → ℝ) :
    formPullback (heisenbergSimReal g c s r) heisenbergTheta p =
      (r ^ 2) • heisenbergTheta p := by
  let R := heisenbergRotReal c s; let D := heisenbergDilReal r
  have hL := hasFDerivAt_heisenbergLeftMulReal g (R (D p))
  have hR := hasFDerivAt_heisenbergRotReal c s (D p)
  have hD := hasFDerivAt_heisenbergDilReal r p
  have hf : fderiv ℝ (heisenbergSimReal g c s r) p =
      (fderiv ℝ (heisenbergLeftMulReal g) (R (D p))).comp
        ((fderiv ℝ R (D p)).comp (fderiv ℝ D p)) := by
    change fderiv ℝ (heisenbergLeftMulReal g ∘ (R ∘ D)) p = _
    rw [(hL.comp p (hR.comp p hD)).fderiv, hL.fderiv, hR.fderiv, hD.fderiv]
  ext v; rw [formPullback_apply, hf]
  have h1 := congrArg (fun α : (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ =>
    α (fun i => fderiv ℝ R (D p) (fderiv ℝ D p (v i))))
    (congrFun (formPullback_heisenbergLeftMul_theta g) (R (D p)))
  have h2 := congrArg (fun α : (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ =>
    α (fun i => fderiv ℝ D p (v i))) (congrFun (formPullback_heisenbergRot_theta hc) (D p))
  exact h1.trans (h2.trans (congrArg (fun α : (Fin 3 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ => α v)
    (formPullback_heisenbergDil_theta r p)))

theorem formPullback_heisenbergSim_volume (g : Fin 3 → ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) (p : Fin 3 → ℝ) :
    formPullback (heisenbergSimReal g c s r)
        (formWedge heisenbergTheta (extDeriv heisenbergTheta)) p =
      (r ^ 4) • formWedge heisenbergTheta (extDeriv heisenbergTheta) p := by
  have hcont : ContDiffAt ℝ 2 (heisenbergSimReal g c s r) p :=
    ((contDiff_heisenbergLeftMulReal g).comp
      ((heisenbergRotCLM c s).contDiff.comp (heisenbergDilCLM r).contDiff)).contDiffAt
  simpa [show (r ^ 2) ^ 2 = r ^ 4 by ring] using
    formPullback_wedge_extDeriv_of_contactConformal hcont
      (differentiableAt_heisenbergTheta p) (differentiableAt_heisenbergTheta _)
      (differentiableAt_const (r ^ 2))
      (Filter.Eventually.of_forall (formPullback_heisenbergSim_theta g hc r))

theorem heisenbergKernel_sim (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) (p q : ℂ × ℝ) :
    heisenbergKernel (heisenbergSim g c s r p) (heisenbergSim g c s r q) =
      ((r ^ 2 : ℝ) : ℂ) * heisenbergKernel p q := by
  rw [heisenbergSim_def, heisenbergSim_def, heisenbergKernel_leftMul, heisenbergKernel_rot hc,
    heisenbergKernel_dil]
theorem crossRatio_heisenbergSim (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    {r : ℝ} (hr : r ≠ 0) (a b d₁ d₂ : ℂ × ℝ) :
    crossRatio siegelForm
      (siegelNullLift (heisenbergSim g c s r a).1 (heisenbergSim g c s r a).2)
      (siegelNullLift (heisenbergSim g c s r b).1 (heisenbergSim g c s r b).2)
      (siegelNullLift (heisenbergSim g c s r d₁).1 (heisenbergSim g c s r d₁).2)
      (siegelNullLift (heisenbergSim g c s r d₂).1 (heisenbergSim g c s r d₂).2) =
    crossRatio siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
      (siegelNullLift d₁.1 d₁.2) (siegelNullLift d₂.1 d₂.2) := by
  simp only [crossRatio_def, ← heisenbergKernel_def, heisenbergKernel_sim g hc r]
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr)
  field_simp [hr2]
theorem tripleProduct_heisenbergSim (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) (a b d : ℂ × ℝ) :
    tripleProduct siegelForm
      (siegelNullLift (heisenbergSim g c s r a).1 (heisenbergSim g c s r a).2)
      (siegelNullLift (heisenbergSim g c s r b).1 (heisenbergSim g c s r b).2)
      (siegelNullLift (heisenbergSim g c s r d).1 (heisenbergSim g c s r d).2) =
    ((r ^ 6 : ℝ) : ℂ) * tripleProduct siegelForm (siegelNullLift a.1 a.2)
      (siegelNullLift b.1 b.2) (siegelNullLift d.1 d.2) := by
  simp only [tripleProduct_def, ← heisenbergKernel_def, heisenbergKernel_sim g hc r]; push_cast
  ring
theorem triplePhase_heisenbergSim (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    {r : ℝ} (hr : r ≠ 0) (a b d : ℂ × ℝ) :
    triplePhase siegelForm
      (siegelNullLift (heisenbergSim g c s r a).1 (heisenbergSim g c s r a).2)
      (siegelNullLift (heisenbergSim g c s r b).1 (heisenbergSim g c s r b).2)
      (siegelNullLift (heisenbergSim g c s r d).1 (heisenbergSim g c s r d).2) =
    triplePhase siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
      (siegelNullLift d.1 d.2) := by
  rw [triplePhase_def, tripleProduct_heisenbergSim g hc r,
    triplePhase_smul_pos (by positivity : 0 < r ^ 6)]

/-- Compactified Siegel null lift on `(ℂ × ℝ) ∪ {∞}`, with `none` representing `∞`. -/
noncomputable def compactSiegelLift : Option (ℂ × ℝ) → (Fin 3 → ℂ)
  | none => siegelInfLift
  | some p => siegelNullLift p.1 p.2
@[simp] theorem compactSiegelLift_none : compactSiegelLift none = siegelInfLift := by rfl
@[simp] theorem compactSiegelLift_some (p : ℂ × ℝ) :
    compactSiegelLift (some p) = siegelNullLift p.1 p.2 := by rfl
theorem compactSiegelLift_mem_VNull (x : Option (ℂ × ℝ)) :
    compactSiegelLift x ∈ VNull siegelForm := by
  cases x <;> [exact siegelInfLift_mem_VNull; exact siegelNullLift_mem_VNull _ _]
theorem siegelForm_infLift_nullLift (ζ : ℂ) (t : ℝ) :
    siegelForm siegelInfLift (siegelNullLift ζ t) = 1 := by simp [siegelForm_apply]
theorem siegelForm_nullLift_infLift (ζ : ℂ) (t : ℝ) :
    siegelForm (siegelNullLift ζ t) siegelInfLift = 1 := by simp [siegelForm_apply]

/-- Compactified Heisenberg similarity fixing `∞`. -/
def compactHeisenbergSim (g : ℂ × ℝ) (c s r : ℝ) : Option (ℂ × ℝ) → Option (ℂ × ℝ)
  | none => none
  | some p => some (heisenbergSim g c s r p)
@[simp] theorem compactHeisenbergSim_none (g : ℂ × ℝ) (c s r : ℝ) :
    compactHeisenbergSim g c s r none = none := by rfl
@[simp] theorem compactHeisenbergSim_some (g : ℂ × ℝ) (c s r : ℝ) (p : ℂ × ℝ) :
    compactHeisenbergSim g c s r (some p) = some (heisenbergSim g c s r p) := by rfl
theorem compactHeisenbergSim_comp {g₁ g₂ : ℂ × ℝ} {c₁ s₁ c₂ s₂ r₁ r₂ : ℝ}
    (hc₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (x : Option (ℂ × ℝ)) :
    compactHeisenbergSim g₁ c₁ s₁ r₁ (compactHeisenbergSim g₂ c₂ s₂ r₂ x) =
      compactHeisenbergSim (heisenbergLeftMul g₁ (heisenbergRot c₁ s₁ (heisenbergDil r₁ g₂)))
        (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) (r₁ * r₂) x := by
  cases x with | none => rfl | some p => simp [heisenbergSim_comp hc₁]

/-- First-infinity cross-ratio invariance under compactified Heisenberg similarities. -/
theorem crossRatio_compactHeisenbergSim_inf (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    {r : ℝ} (hr : r ≠ 0) (b d₁ d₂ : ℂ × ℝ) :
    crossRatio siegelForm (compactSiegelLift (compactHeisenbergSim g c s r none))
      (compactSiegelLift (compactHeisenbergSim g c s r (some b)))
      (compactSiegelLift (compactHeisenbergSim g c s r (some d₁)))
      (compactSiegelLift (compactHeisenbergSim g c s r (some d₂))) =
    crossRatio siegelForm (compactSiegelLift none) (compactSiegelLift (some b))
      (compactSiegelLift (some d₁)) (compactSiegelLift (some d₂)) := by
  simp only [compactHeisenbergSim_none, compactHeisenbergSim_some, compactSiegelLift_none,
    compactSiegelLift_some, crossRatio_def, siegelForm_nullLift_infLift, one_mul,
    ← heisenbergKernel_def, heisenbergKernel_sim g hc r]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr))

/-- First-infinity triple product scaling by `r²` under compactified Heisenberg similarities. -/
theorem tripleProduct_compactHeisenbergSim_inf (g : ℂ × ℝ) {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) (p q : ℂ × ℝ) :
    tripleProduct siegelForm (compactSiegelLift (compactHeisenbergSim g c s r none))
      (compactSiegelLift (compactHeisenbergSim g c s r (some p)))
      (compactSiegelLift (compactHeisenbergSim g c s r (some q))) =
    ((r ^ 2 : ℝ) : ℂ) * tripleProduct siegelForm (compactSiegelLift none)
      (compactSiegelLift (some p)) (compactSiegelLift (some q)) := by
  simp only [compactHeisenbergSim_none, compactHeisenbergSim_some, compactSiegelLift_none,
    compactSiegelLift_some, tripleProduct_def, siegelForm_infLift_nullLift,
    siegelForm_nullLift_infLift, one_mul, mul_one, ← heisenbergKernel_def,
    heisenbergKernel_sim g hc r]; ring

end HeisenbergSimilarities

/-! ### Proposition (Standard inversion as Siegel coordinate swap) -/

section HeisenbergInversion

/-- Horizontal squared norm `r = x² + y²` of a finite Heisenberg point `(x + iy, t)`. -/
def heisenbergNormSq (p : ℂ × ℝ) : ℝ := p.1.re ^ 2 + p.1.im ^ 2
theorem heisenbergNormSq_def (p : ℂ × ℝ) : heisenbergNormSq p = p.1.re ^ 2 + p.1.im ^ 2 := by rfl
theorem heisenbergNormSq_eq_norm_sq (p : ℂ × ℝ) : heisenbergNormSq p = ‖p.1‖ ^ 2 := by
  rw [heisenbergNormSq_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Heisenberg inversion denominator `D(p) = (x² + y²)² + t²`. -/
def heisenbergDen (p : ℂ × ℝ) : ℝ := (heisenbergNormSq p) ^ 2 + p.2 ^ 2
theorem heisenbergDen_def (p : ℂ × ℝ) : heisenbergDen p = (heisenbergNormSq p) ^ 2 + p.2 ^ 2 := by
  rfl
theorem heisenbergDen_eq_zero_iff (p : ℂ × ℝ) : heisenbergDen p = 0 ↔ p = (0, 0) := by
  refine ⟨fun h => ?_, by rintro rfl; simp [heisenbergDen_def, heisenbergNormSq_def]⟩
  rcases p with ⟨ζ, t⟩; rw [heisenbergDen_def, heisenbergNormSq_def] at h
  have ht : t = 0 := by dsimp at h; nlinarith [sq_nonneg (ζ.re ^ 2 + ζ.im ^ 2), sq_nonneg t]
  have hr : ζ.re ^ 2 + ζ.im ^ 2 = 0 := sq_eq_zero_iff.mp (by dsimp at h; rw [ht] at h; linarith)
  exact Prod.ext (Complex.ext (by dsimp; nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im])
    (by dsimp; nlinarith [sq_nonneg ζ.re, sq_nonneg ζ.im])) ht
theorem heisenbergDen_pos {p : ℂ × ℝ} (hp : p ≠ (0, 0)) : 0 < heisenbergDen p :=
  lt_of_le_of_ne (by rw [heisenbergDen_def]; positivity)
    (Ne.symm (mt (heisenbergDen_eq_zero_iff p).mp hp))

/-- Standard finite Heisenberg inversion
`I(x + iy, t) = (2(-rx + ty)/D + i·2(-tx - ry)/D, -4t/D)`. -/
noncomputable def heisenbergInv (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨2 * (-heisenbergNormSq p * p.1.re + p.2 * p.1.im) / heisenbergDen p,
    2 * (-p.2 * p.1.re - heisenbergNormSq p * p.1.im) / heisenbergDen p⟩,
    -4 * p.2 / heisenbergDen p)

/-- Real-coordinate Heisenberg inversion `I : ℝ³ → ℝ³`. -/
noncomputable def heisenbergInvReal (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  heisenbergToReal (heisenbergInv (realToHeisenberg p))
theorem heisenbergInvReal_apply (p : Fin 3 → ℝ) :
    let r := p 0 ^ 2 + p 1 ^ 2; let D := r ^ 2 + p 2 ^ 2
    heisenbergInvReal p =
      ![2 * (-r * p 0 + p 2 * p 1) / D, 2 * (-p 2 * p 0 - r * p 1) / D, -4 * p 2 / D] := by
  ext i; fin_cases i <;>
    simp [heisenbergInvReal, heisenbergInv, heisenbergDen_def, heisenbergNormSq_def]

/-- Projective lift multiplier `α(p) = (-2r - 2it) / D` for standard Heisenberg inversion. -/
noncomputable def heisenbergInvAlpha (p : ℂ × ℝ) : ℂ :=
  ((-2 * heisenbergNormSq p : ℝ) + (-2 * p.2 : ℝ) * Complex.I) / (heisenbergDen p : ℂ)
theorem heisenbergInvAlpha_def (p : ℂ × ℝ) : heisenbergInvAlpha p =
    ((-2 * heisenbergNormSq p : ℝ) + (-2 * p.2 : ℝ) * Complex.I) / (heisenbergDen p : ℂ) := by
  rfl
theorem heisenbergInv_fst_eq (p : ℂ × ℝ) : (heisenbergInv p).1 = heisenbergInvAlpha p * p.1 := by
  apply Complex.ext <;>
  · simp only [heisenbergInv, heisenbergInvAlpha_def, Complex.mul_re, Complex.mul_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
theorem norm_sq_heisenbergInvAlpha {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    ‖heisenbergInvAlpha p‖ ^ 2 = 4 / heisenbergDen p := by
  have hD : heisenbergDen p ≠ 0 := (heisenbergDen_pos hp).ne'
  rw [heisenbergInvAlpha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg
    (heisenbergDen_pos hp).le, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
    mul_one, zero_add]
  rw [show (-2 * heisenbergNormSq p) * (-2 * heisenbergNormSq p) + (-2 * p.2) * (-2 * p.2) =
    4 * heisenbergDen p by rw [heisenbergDen_def]; ring]; field_simp [hD]
theorem heisenbergInvAlpha_ne_zero {p : ℂ × ℝ} (hp : p ≠ (0, 0)) : heisenbergInvAlpha p ≠ 0 := by
  intro h0; have h := norm_sq_heisenbergInvAlpha hp
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) (heisenbergDen_pos hp)]
theorem heisenbergNormSq_heisenbergInv {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    heisenbergNormSq (heisenbergInv p) = 4 * heisenbergNormSq p / heisenbergDen p := by
  rw [heisenbergNormSq_eq_norm_sq, heisenbergInv_fst_eq, norm_mul, mul_pow,
    norm_sq_heisenbergInvAlpha hp, ← heisenbergNormSq_eq_norm_sq]; ring

/-- Siegel projective coordinate swap `σ(Z₀, Z₁, Z₂) = (Z₂, Z₁, Z₀)`. -/
def siegelSwap : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun Z := ![Z 2, Z 1, Z 0]
  invFun Z := ![Z 2, Z 1, Z 0]
  map_add' Z W := by ext i; fin_cases i <;> simp
  map_smul' c Z := by ext i; fin_cases i <;> simp
  left_inv Z := by ext i; fin_cases i <;> rfl
  right_inv Z := by ext i; fin_cases i <;> rfl
theorem siegelSwap_apply (Z : Fin 3 → ℂ) : siegelSwap Z = ![Z 2, Z 1, Z 0] := by rfl
@[simp] theorem siegelSwap_zero (Z : Fin 3 → ℂ) : siegelSwap Z 0 = Z 2 := by rfl
@[simp] theorem siegelSwap_one (Z : Fin 3 → ℂ) : siegelSwap Z 1 = Z 1 := by rfl
@[simp] theorem siegelSwap_two (Z : Fin 3 → ℂ) : siegelSwap Z 2 = Z 0 := by rfl
theorem siegelSwap_isHermitianUnitary : IsHermitianUnitary siegelForm siegelSwap := by
  rw [isHermitianUnitary_iff]; intro Z W
  simp only [siegelForm_apply, siegelSwap_zero, siegelSwap_one, siegelSwap_two]; ring
theorem siegelForm_siegelSwap (Z W : Fin 3 → ℂ) :
    siegelForm (siegelSwap Z) (siegelSwap W) = siegelForm Z W :=
  (isHermitianUnitary_iff siegelForm siegelSwap).mp siegelSwap_isHermitianUnitary Z W
theorem siegelSwap_infLift : siegelSwap siegelInfLift = siegelNullLift 0 0 := by
  ext i; fin_cases i <;> simp
theorem siegelSwap_origin : siegelSwap (siegelNullLift 0 0) = siegelInfLift := by
  ext i; fin_cases i <;> simp

/-- Standard Heisenberg inversion lifts projectively to the Siegel coordinate swap `σ`. -/
theorem siegelNullLift_heisenbergInv {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 =
      heisenbergInvAlpha p • siegelSwap (siegelNullLift p.1 p.2) := by
  have hD : (heisenbergDen p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heisenbergDen_pos hp).ne'
  ext i; fin_cases i
  · change siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 0 =
      heisenbergInvAlpha p * siegelSwap (siegelNullLift p.1 p.2) 0
    simp only [siegelNullLift_zero, siegelSwap_zero, siegelNullLift_two, mul_one,
      ← heisenbergNormSq_eq_norm_sq, heisenbergNormSq_heisenbergInv hp, heisenbergInvAlpha_def]
    change (-(((4 * heisenbergNormSq p / heisenbergDen p : ℝ) : ℂ)) +
      Complex.I * ((-4 * p.2 / heisenbergDen p : ℝ) : ℂ)) / 2 = _
    push_cast; field_simp [hD]; ring
  · change siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 1 =
      heisenbergInvAlpha p * siegelSwap (siegelNullLift p.1 p.2) 1
    simp only [siegelNullLift_one, siegelSwap_one, heisenbergInv_fst_eq]
  · change siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2 2 =
      heisenbergInvAlpha p * siegelSwap (siegelNullLift p.1 p.2) 2
    simp only [siegelNullLift_two, siegelSwap_two, siegelNullLift_zero,
      ← heisenbergNormSq_eq_norm_sq, heisenbergInvAlpha_def]
    have hDdef : (heisenbergDen p : ℂ) = ((heisenbergNormSq p : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) := by
      rw [heisenbergDen_def]; push_cast; ring
    field_simp [hD]; rw [hDdef]; push_cast; linear_combination 2 * (p.2 : ℂ) ^ 2 * Complex.I_sq

theorem heisenbergDen_heisenbergInv {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    heisenbergDen (heisenbergInv p) = 16 / heisenbergDen p := by
  have hD : heisenbergDen p ≠ 0 := (heisenbergDen_pos hp).ne'
  rw [heisenbergDen_def, heisenbergNormSq_heisenbergInv hp]
  change (4 * heisenbergNormSq p / heisenbergDen p) ^ 2 + (-4 * p.2 / heisenbergDen p) ^ 2 =
    16 / heisenbergDen p
  field_simp [hD]; linear_combination 16 * (heisenbergDen_def p).symm

theorem heisenbergInv_ne_zero {p : ℂ × ℝ} (hp : p ≠ (0, 0)) : heisenbergInv p ≠ (0, 0) := by
  intro h0; have h := heisenbergDen_heisenbergInv hp
  rw [h0, (heisenbergDen_eq_zero_iff (0, 0)).mpr rfl] at h
  linarith [div_pos (by norm_num : (0 : ℝ) < 16) (heisenbergDen_pos hp)]

theorem heisenbergInv_involutive {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    heisenbergInv (heisenbergInv p) = p := by
  have hD : heisenbergDen p ≠ 0 := (heisenbergDen_pos hp).ne'
  have hDI := heisenbergDen_heisenbergInv hp
  have hαI : heisenbergInvAlpha (heisenbergInv p) * heisenbergInvAlpha p = 1 := by
    have hD' : (heisenbergDen p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    rw [heisenbergInvAlpha_def, heisenbergInvAlpha_def, heisenbergNormSq_heisenbergInv hp, hDI]
    change (((-2 * (4 * heisenbergNormSq p / heisenbergDen p) : ℝ) : ℂ) +
        ((-2 * (-4 * p.2 / heisenbergDen p) : ℝ) : ℂ) * Complex.I) /
        ((16 / heisenbergDen p : ℝ) : ℂ) * _ = 1
    have hdef : (heisenbergNormSq p : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 = (heisenbergDen p : ℂ) := by
      rw [heisenbergDen_def]; push_cast; ring
    push_cast; field_simp [hD']; linear_combination 16 * hdef - 16 * (p.2 : ℂ) ^ 2 * Complex.I_sq
  rcases p with ⟨ζ, t⟩
  refine Prod.ext (by rw [heisenbergInv_fst_eq, heisenbergInv_fst_eq, ← mul_assoc, hαI, one_mul])
    (by change -4 * (-4 * t / heisenbergDen (ζ, t)) / heisenbergDen (heisenbergInv (ζ, t)) = t
        rw [hDI]; field_simp [hD]; ring)

/-- Compactified Heisenberg inversion `I_∂` exchanging `0` and `∞`. -/
noncomputable def compactHeisenbergInv : Option (ℂ × ℝ) → Option (ℂ × ℝ)
  | none => some (0, 0)
  | some p => if p = (0, 0) then none else some (heisenbergInv p)
@[simp] theorem compactHeisenbergInv_none : compactHeisenbergInv none = some (0, 0) := by rfl
@[simp] theorem compactHeisenbergInv_origin : compactHeisenbergInv (some (0, 0)) = none := by
  simp [compactHeisenbergInv]
theorem compactHeisenbergInv_some_of_ne_zero {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    compactHeisenbergInv (some p) = some (heisenbergInv p) := by simp [compactHeisenbergInv, hp]

/-- Compactified Heisenberg inversion is an involution on `(ℂ × ℝ) ∪ {∞}`. -/
theorem compactHeisenbergInv_involutive (x : Option (ℂ × ℝ)) :
    compactHeisenbergInv (compactHeisenbergInv x) = x := by
  cases x with
  | none => simp
  | some p =>
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [compactHeisenbergInv_some_of_ne_zero hp,
        compactHeisenbergInv_some_of_ne_zero (heisenbergInv_ne_zero hp),
        heisenbergInv_involutive hp]

/-- Kernel covariance law under standard Heisenberg inversion. -/
theorem heisenbergKernel_heisenbergInv {p q : ℂ × ℝ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    heisenbergKernel (heisenbergInv p) (heisenbergInv q) =
      heisenbergInvAlpha p * star (heisenbergInvAlpha q) * heisenbergKernel p q := by
  rw [heisenbergKernel_def, heisenbergKernel_def, siegelNullLift_heisenbergInv hp,
    siegelNullLift_heisenbergInv hq]
  simp only [LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul,
    siegelForm_siegelSwap, Complex.star_def]; ring
theorem crossRatio_heisenbergInv {a b c d : ℂ × ℝ}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    crossRatio siegelForm
      (siegelNullLift (heisenbergInv a).1 (heisenbergInv a).2)
      (siegelNullLift (heisenbergInv b).1 (heisenbergInv b).2)
      (siegelNullLift (heisenbergInv c).1 (heisenbergInv c).2)
      (siegelNullLift (heisenbergInv d).1 (heisenbergInv d).2) =
    crossRatio siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
      (siegelNullLift c.1 c.2) (siegelNullLift d.1 d.2) := by
  simp only [crossRatio_def, ← heisenbergKernel_def, heisenbergKernel_heisenbergInv hc ha,
    heisenbergKernel_heisenbergInv hd hb, heisenbergKernel_heisenbergInv hd ha,
    heisenbergKernel_heisenbergInv hc hb]
  have ha' := star_ne_zero.mpr (heisenbergInvAlpha_ne_zero ha)
  have hb' := star_ne_zero.mpr (heisenbergInvAlpha_ne_zero hb)
  field_simp [ha', hb', heisenbergInvAlpha_ne_zero hc, heisenbergInvAlpha_ne_zero hd]
theorem tripleProduct_heisenbergInv {a b c : ℂ × ℝ}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0)) :
    tripleProduct siegelForm
      (siegelNullLift (heisenbergInv a).1 (heisenbergInv a).2)
      (siegelNullLift (heisenbergInv b).1 (heisenbergInv b).2)
      (siegelNullLift (heisenbergInv c).1 (heisenbergInv c).2) =
    ((‖heisenbergInvAlpha a‖ ^ 2 * ‖heisenbergInvAlpha b‖ ^ 2 *
        ‖heisenbergInvAlpha c‖ ^ 2 : ℝ) : ℂ) *
      tripleProduct siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
        (siegelNullLift c.1 c.2) := by
  simp only [tripleProduct_def, ← heisenbergKernel_def, heisenbergKernel_heisenbergInv ha hb,
    heisenbergKernel_heisenbergInv hb hc, heisenbergKernel_heisenbergInv hc ha]
  push_cast
  rw [← complex_mul_star_self (heisenbergInvAlpha a),
    ← complex_mul_star_self (heisenbergInvAlpha b),
    ← complex_mul_star_self (heisenbergInvAlpha c)]; ring
theorem triplePhase_heisenbergInv {a b c : ℂ × ℝ}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0)) :
    triplePhase siegelForm
      (siegelNullLift (heisenbergInv a).1 (heisenbergInv a).2)
      (siegelNullLift (heisenbergInv b).1 (heisenbergInv b).2)
      (siegelNullLift (heisenbergInv c).1 (heisenbergInv c).2) =
    triplePhase siegelForm (siegelNullLift a.1 a.2) (siegelNullLift b.1 b.2)
      (siegelNullLift c.1 c.2) := by
  rw [triplePhase_def, tripleProduct_heisenbergInv ha hb hc]
  exact triplePhase_smul_pos (by
    have := norm_pos_iff.mpr (heisenbergInvAlpha_ne_zero ha)
    have := norm_pos_iff.mpr (heisenbergInvAlpha_ne_zero hb)
    have := norm_pos_iff.mpr (heisenbergInvAlpha_ne_zero hc); positivity)

theorem heisenbergKernel_heisenbergInv_origin {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    heisenbergKernel (heisenbergInv p) (0, 0) = heisenbergInvAlpha p := by
  rw [heisenbergKernel_def, siegelNullLift_heisenbergInv hp, ← siegelSwap_infLift]
  simp only [LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, smul_eq_mul,
    siegelForm_siegelSwap, siegelForm_nullLift_infLift, mul_one]
theorem heisenbergKernel_origin_heisenbergInv {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    heisenbergKernel (0, 0) (heisenbergInv p) = star (heisenbergInvAlpha p) := by
  rw [← heisenbergKernel_conj, heisenbergKernel_heisenbergInv_origin hp]
private theorem sf_inv_orig {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    siegelForm (siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2) (siegelNullLift 0 0) =
      heisenbergInvAlpha p := heisenbergKernel_heisenbergInv_origin hp
private theorem sf_orig_inv {p : ℂ × ℝ} (hp : p ≠ (0, 0)) :
    siegelForm (siegelNullLift 0 0) (siegelNullLift (heisenbergInv p).1 (heisenbergInv p).2) =
      star (heisenbergInvAlpha p) := heisenbergKernel_origin_heisenbergInv hp

/-- First-infinity cross-ratio invariance under compactified Heisenberg inversion. -/
theorem crossRatio_compactHeisenbergInv_inf {b c d : ℂ × ℝ}
    (hb : b ≠ (0, 0)) (hc : c ≠ (0, 0)) (hd : d ≠ (0, 0)) :
    crossRatio siegelForm (compactSiegelLift (compactHeisenbergInv none))
      (compactSiegelLift (compactHeisenbergInv (some b)))
      (compactSiegelLift (compactHeisenbergInv (some c)))
      (compactSiegelLift (compactHeisenbergInv (some d))) =
    crossRatio siegelForm (compactSiegelLift none) (compactSiegelLift (some b))
      (compactSiegelLift (some c)) (compactSiegelLift (some d)) := by
  rw [compactHeisenbergInv_none, compactHeisenbergInv_some_of_ne_zero hb,
    compactHeisenbergInv_some_of_ne_zero hc, compactHeisenbergInv_some_of_ne_zero hd]
  simp only [compactSiegelLift_some, compactSiegelLift_none, crossRatio_def,
    siegelForm_nullLift_infLift, one_mul, sf_inv_orig hc, sf_inv_orig hd, ← heisenbergKernel_def,
    heisenbergKernel_heisenbergInv hd hb, heisenbergKernel_heisenbergInv hc hb]
  have hb' := star_ne_zero.mpr (heisenbergInvAlpha_ne_zero hb)
  field_simp [hb', heisenbergInvAlpha_ne_zero hc, heisenbergInvAlpha_ne_zero hd]

/-- First-infinity triple-product scaling under compactified Heisenberg inversion. -/
theorem tripleProduct_compactHeisenbergInv_inf {p q : ℂ × ℝ}
    (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    tripleProduct siegelForm (compactSiegelLift (compactHeisenbergInv none))
      (compactSiegelLift (compactHeisenbergInv (some p)))
      (compactSiegelLift (compactHeisenbergInv (some q))) =
    ((‖heisenbergInvAlpha p‖ ^ 2 * ‖heisenbergInvAlpha q‖ ^ 2 : ℝ) : ℂ) *
      tripleProduct siegelForm (compactSiegelLift none) (compactSiegelLift (some p))
        (compactSiegelLift (some q)) := by
  rw [compactHeisenbergInv_none, compactHeisenbergInv_some_of_ne_zero hp,
    compactHeisenbergInv_some_of_ne_zero hq]
  simp only [compactSiegelLift_some, compactSiegelLift_none, tripleProduct_def,
    siegelForm_infLift_nullLift, siegelForm_nullLift_infLift, one_mul, mul_one,
    sf_orig_inv hp, sf_inv_orig hq, ← heisenbergKernel_def, heisenbergKernel_heisenbergInv hp hq]
  push_cast
  rw [← complex_mul_star_self (heisenbergInvAlpha p),
    ← complex_mul_star_self (heisenbergInvAlpha q)]; ring

private theorem realToHeisenberg_ne_zero_iff (p : Fin 3 → ℝ) :
    realToHeisenberg p ≠ (0, 0) ↔ p ≠ 0 := by
  refine ⟨fun h h0 => h (by rw [h0]; rfl), fun h h0 => h ?_⟩
  rw [← heisenbergToReal_realToHeisenberg p, h0]; ext i; fin_cases i <;> simp

private theorem contDiff_heisenbergDenReal :
    ContDiff ℝ 2 (fun p : Fin 3 → ℝ => heisenbergDen (realToHeisenberg p)) := by
  rw [show (fun p : Fin 3 → ℝ => heisenbergDen (realToHeisenberg p)) =
      fun p => (coordProj 0 p ^ 2 + coordProj 1 p ^ 2) ^ 2 + coordProj 2 p ^ 2 by
      ext p; simp [heisenbergDen_def, heisenbergNormSq_def, coordProj]]
  exact ((((coordProj 0).contDiff.pow 2).add ((coordProj 1).contDiff.pow 2)).pow 2).add
    ((coordProj 2).contDiff.pow 2)

theorem contDiffAt_heisenbergInvReal {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ 2 heisenbergInvReal p := by
  have hDne' : (p 0 ^ 2 + p 1 ^ 2) ^ 2 + p 2 ^ 2 ≠ 0 := by
    simpa [heisenbergDen_def, heisenbergNormSq_def] using
      (heisenbergDen_pos ((realToHeisenberg_ne_zero_iff p).mpr hp)).ne'
  have hc (i : Fin 3) : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => q i) p :=
    (coordProj i).contDiff.contDiffAt
  have hr := ((hc 0).pow 2).add ((hc 1).pow 2); have hD := (hr.pow 2).add ((hc 2).pow 2)
  rw [contDiffAt_pi]; intro i; fin_cases i <;> dsimp
  · rw [show (fun q => heisenbergInvReal q 0) = fun q =>
        (2 * (-(q 0 ^ 2 + q 1 ^ 2) * q 0 + q 2 * q 1)) / ((q 0 ^ 2 + q 1 ^ 2) ^ 2 + q 2 ^ 2) by
        ext q; rw [heisenbergInvReal_apply]; rfl]
    exact (contDiffAt_const.mul ((hr.neg.mul (hc 0)).add ((hc 2).mul (hc 1)))).div hD hDne'
  · rw [show (fun q => heisenbergInvReal q 1) = fun q =>
        (2 * (-q 2 * q 0 - (q 0 ^ 2 + q 1 ^ 2) * q 1)) / ((q 0 ^ 2 + q 1 ^ 2) ^ 2 + q 2 ^ 2) by
        ext q; rw [heisenbergInvReal_apply]; rfl]
    exact (contDiffAt_const.mul (((hc 2).neg.mul (hc 0)).sub (hr.mul (hc 1)))).div hD hDne'
  · rw [show (fun q => heisenbergInvReal q 2) = fun q =>
        (-4 * q 2) / ((q 0 ^ 2 + q 1 ^ 2) ^ 2 + q 2 ^ 2) by
        ext q; rw [heisenbergInvReal_apply]; rfl]
    exact (contDiffAt_const.mul (hc 2)).div hD hDne'

private theorem differentiableAt_heisenbergInvAlphaReal {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ => heisenbergInvAlpha (realToHeisenberg q)) p := by
  have hDne : (heisenbergDen (realToHeisenberg p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (heisenbergDen_pos ((realToHeisenberg_ne_zero_iff p).mpr hp)).ne'
  rw [show (fun q : Fin 3 → ℝ => heisenbergInvAlpha (realToHeisenberg q)) =
      fun q => (Complex.ofRealCLM (-2 * (q 0 ^ 2 + q 1 ^ 2)) +
        Complex.ofRealCLM (-2 * q 2) * Complex.I) *
        (Complex.ofRealCLM (heisenbergDen (realToHeisenberg q)))⁻¹ by
      ext q; simp [heisenbergInvAlpha_def, heisenbergNormSq_def, div_eq_mul_inv]]
  have hd (i : Fin 3) := (coordProj i).differentiableAt (x := p)
  exact ((Complex.ofRealCLM.differentiableAt.comp p
      ((((hd 0).pow 2).add ((hd 1).pow 2)).const_mul (-2))).fun_add
    ((Complex.ofRealCLM.differentiableAt.comp p ((hd 2).const_mul (-2))).mul_const
      Complex.I)).fun_mul
    ((Complex.ofRealCLM.differentiableAt.comp p
      ((contDiff_heisenbergDenReal.differentiable (by simp)) p)).fun_inv hDne)

private noncomputable def siegelSwapRealCLM : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap (siegelSwap.toLinearMap.restrictScalars ℝ)

/-- Pointwise contact-conformal pullback law for standard Heisenberg inversion:
`I* θ_p = (4 / D(p)) θ_p` for `p ≠ 0`. -/
theorem formPullback_heisenbergInv_theta {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    formPullback heisenbergInvReal heisenbergTheta p =
      (4 / heisenbergDen (realToHeisenberg p)) • heisenbergTheta p := by
  have hp' : realToHeisenberg p ≠ (0, 0) := (realToHeisenberg_ne_zero_iff p).mpr hp
  have hlift_eq : (fun q => siegelNullLiftReal (heisenbergInvReal q)) =ᶠ[𝓝 p]
      fun q => heisenbergInvAlpha (realToHeisenberg q) •
        siegelSwapRealCLM (siegelNullLiftReal q) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq
    rw [siegelNullLiftReal_def, heisenbergInvReal, realToHeisenberg_heisenbergToReal,
      siegelNullLift_heisenbergInv ((realToHeisenberg_ne_zero_iff q).mpr hq)]; rfl
  have hderiv_eq := (fderiv_comp p (differentiableAt_siegelNullLiftReal _)
    ((contDiffAt_heisenbergInvReal hp).differentiableAt (by simp))).symm.trans
    (hlift_eq.fderiv_eq.trans ((differentiableAt_heisenbergInvAlphaReal hp).hasFDerivAt.smul
      (siegelSwapRealCLM.hasFDerivAt.comp p
        (differentiableAt_siegelNullLiftReal p).hasFDerivAt)).fderiv)
  ext v; have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, formPullback_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    show (fun i : Fin 1 => fderiv ℝ heisenbergInvReal p (![v 0] i)) =
      ![fderiv ℝ heisenbergInvReal p (v 0)] by ext i j; fin_cases i; rfl,
    heisenbergTheta_eq_two_im_siegelForm, heisenbergTheta_eq_two_im_siegelForm]
  have hfv : fderiv ℝ siegelNullLiftReal (heisenbergInvReal p)
      (fderiv ℝ heisenbergInvReal p (v 0)) =
      heisenbergInvAlpha (realToHeisenberg p) • siegelSwap (fderiv ℝ siegelNullLiftReal p (v 0)) +
      (fderiv ℝ (fun q => heisenbergInvAlpha (realToHeisenberg q)) p (v 0)) •
        siegelSwap (siegelNullLiftReal p) := by
    simpa [siegelSwapRealCLM] using
      congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℂ) => L (v 0)) hderiv_eq
  have hsI : siegelNullLiftReal (heisenbergInvReal p) =
      heisenbergInvAlpha (realToHeisenberg p) • siegelSwap (siegelNullLiftReal p) := by
    rw [siegelNullLiftReal_def, heisenbergInvReal, realToHeisenberg_heisenbergToReal,
      siegelNullLift_heisenbergInv hp']; rfl
  have hm : heisenbergInvAlpha (realToHeisenberg p) *
      (starRingEnd ℂ) (heisenbergInvAlpha (realToHeisenberg p)) =
      ((4 / heisenbergDen (realToHeisenberg p) : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sq_heisenbergInvAlpha hp']
  have hnull : siegelForm (siegelNullLiftReal p) (siegelNullLiftReal p) = 0 :=
    self_eq_zero_of_mem_VNull (siegelNullLift_mem_VNull _ _)
  have hpair : siegelForm
      (fderiv ℝ siegelNullLiftReal (heisenbergInvReal p) (fderiv ℝ heisenbergInvReal p (v 0)))
      (siegelNullLiftReal (heisenbergInvReal p)) =
      ((4 / heisenbergDen (realToHeisenberg p) : ℝ) : ℂ) *
        siegelForm (fderiv ℝ siegelNullLiftReal p (v 0)) (siegelNullLiftReal p) := by
    rw [hfv, hsI]
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply,
      smul_eq_mul, siegelForm_siegelSwap, hnull, mul_zero, add_zero]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ _), hm]
  rw [hpair, Complex.im_ofReal_mul]; ring

/-- Top-degree contact-volume scaling under standard Heisenberg inversion:
`I* (θ ∧ dθ)_p = (4 / D(p))² (θ ∧ dθ)_p` for `p ≠ 0`. -/
theorem formPullback_heisenbergInv_volume {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    formPullback heisenbergInvReal (formWedge heisenbergTheta (extDeriv heisenbergTheta)) p =
      ((4 / heisenbergDen (realToHeisenberg p)) ^ 2) •
        formWedge heisenbergTheta (extDeriv heisenbergTheta) p := by
  have hlam : DifferentiableAt ℝ
      (fun q : Fin 3 → ℝ => 4 / heisenbergDen (realToHeisenberg q)) p := by
    simpa only [div_eq_mul_inv] using (((contDiff_heisenbergDenReal.differentiable (by simp))
      p).fun_inv (heisenbergDen_pos ((realToHeisenberg_ne_zero_iff p).mpr hp)).ne').const_mul
      (4 : ℝ)
  exact formPullback_wedge_extDeriv_of_contactConformal (contDiffAt_heisenbergInvReal hp)
    (differentiableAt_heisenbergTheta p) (differentiableAt_heisenbergTheta _) hlam
    (by filter_upwards [isOpen_ne.mem_nhds hp] with q hq; exact formPullback_heisenbergInv_theta hq)

end HeisenbergInversion

end

end Papers.arxiv_2606_26129
