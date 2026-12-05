module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Consonni, Luca Magri, "Precursors
   of extreme events and critical transitions", arXiv:2604.12869 (v1),
   https://arxiv.org/abs/2604.12869v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Covariant Lyapunov Vector (CLV) Projection Equation and Sphere Invariance

This module formalizes the foundational tangent-space definitions and differential-equation
results from Sections II and III of Consonni and Magri (`arXiv:2604.12869v1`), developed under
standard Lean axioms:

1. **Instantaneous Lyapunov Exponent (ILE)**: the Rayleigh quotient
   `ile J w = ⟪J w, w⟫ / ‖w‖ ^ 2` along a tangent vector `w`, including scale invariance and
   the operator-norm bound `|ile J w| ≤ ‖J‖`.
2. **Orthogonal Projection**: the projection `orthProjVec u w = w - ⟪u, w⟫ u` onto the
   hyperplane `uᗮ`, its idempotence and orthogonality for unit vectors `‖u‖ = 1`, and the
   orthogonal Pythagorean decomposition of `w`.
3. **CLV Projection Vector Field**: the nonlinear vector field
   `clvRhs J u = J u - ⟪u, J u⟫ u = orthProjVec u (J u)`, its odd symmetry, and its tangency
   `⟪clvRhs J u, u⟫ = 0` on the unit sphere `S^{d-1}`.
4. **Unit-Sphere Norm Invariance**: every solution `u(t)` of `u̇ = clvRhs (J t) (u t)` along a
   continuous Jacobian family `J` starting on the unit sphere (`‖u t₀‖ = 1`) remains on the
   unit sphere (`‖u t‖ = 1`) for all `t : ℝ`.
5. **Derivation from Variational Dynamics**: normalizing any non-vanishing solution `û(t)` of
   the linear variational equation `û̇ = J(t) û(t)` via `u(t) = ‖û(t)‖⁻¹ • û(t)` yields a
   unit-norm solution of the nonlinear CLV projection ODE `u̇ = clvRhs (J t) (u t)`.
-/

@[expose] public section

namespace Papers.arxiv_2604_12869

open scoped InnerProductSpace

/-! ### Instantaneous Lyapunov Exponent (ILE) -/

/-- The instantaneous Lyapunov exponent (ILE) of a Jacobian matrix `J` along a tangent vector `w`,
defined as the Rayleigh quotient `⟪J w, w⟫ / ‖w‖ ^ 2`. -/
noncomputable def ile {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪Matrix.toEuclideanLin J w, w⟫_ℝ / ‖w‖ ^ 2

theorem ile_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ile J w = ⟪Matrix.toEuclideanLin J w, w⟫_ℝ / ‖w‖ ^ 2 :=
  rfl

theorem ile_eq_inner_self_div {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ile J w = ⟪w, Matrix.toEuclideanLin J w⟫_ℝ / ‖w‖ ^ 2 := by
  rw [ile_def, real_inner_comm]

@[simp]
theorem ile_of_norm_eq_one {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ile J u = ⟪Matrix.toEuclideanLin J u, u⟫_ℝ := by
  simp [ile, hu]

@[simp]
theorem ile_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    ile J 0 = 0 := by
  simp [ile]

theorem ile_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    ile J (c • w) = ile J w := by
  rw [ile_def, ile_def, map_smul, inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [RCLike.conj_to_real]
  field_simp [hc]

theorem ile_neg {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ile J (-w) = ile J w := by
  simpa using ile_smul J w (c := -1) (by norm_num)

theorem abs_ile_le_opNorm {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    |ile J w| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ := by
  by_cases hw : w = 0
  · subst hw
    simp
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hcs : |⟪Matrix.toEuclideanLin J w, w⟫_ℝ| ≤ ‖Matrix.toEuclideanLin J w‖ * ‖w‖ :=
      abs_real_inner_le_norm _ _
    have hop : ‖Matrix.toEuclideanLin J w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ * ‖w‖ := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [ile_def, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    nlinarith [norm_nonneg w]

/-! ### Orthogonal Projection onto `uᗮ` -/

/-- Orthogonal projection of a tangent vector `w` onto the hyperplane orthogonal to `u`,
given by `(I - u uᵀ) w = w - ⟪u, w⟫ u`. -/
noncomputable def orthProjVec {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w - ⟪u, w⟫_ℝ • u

theorem orthProjVec_def {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u w = w - ⟪u, w⟫_ℝ • u :=
  rfl

@[simp]
theorem orthProjVec_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u 0 = 0 := by
  simp [orthProjVec]

theorem orthProjVec_add {d : ℕ} (u w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u (w₁ + w₂) = orthProjVec u w₁ + orthProjVec u w₂ := by
  simp [orthProjVec, inner_add_right, add_smul]
  abel

theorem orthProjVec_sub {d : ℕ} (u w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u (w₁ - w₂) = orthProjVec u w₁ - orthProjVec u w₂ := by
  simp [orthProjVec, inner_sub_right, sub_smul]
  abel

theorem orthProjVec_smul {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u (c • w) = c • orthProjVec u w := by
  simp [orthProjVec, inner_smul_right, smul_sub, smul_smul]

theorem orthProjVec_neg {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u (-w) = -orthProjVec u w := by
  simp [orthProjVec, inner_neg_right, neg_smul, sub_eq_add_neg]
  abel

@[simp]
theorem orthProjVec_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    orthProjVec u u = 0 := by
  simp [orthProjVec, hu]

@[simp]
theorem inner_orthProjVec_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪orthProjVec u w, u⟫_ℝ = 0 := by
  simp [orthProjVec, inner_sub_left, inner_smul_left, real_inner_comm, hu]

@[simp]
theorem inner_self_orthProjVec {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪u, orthProjVec u w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_orthProjVec_self hu]

theorem orthProjVec_idempotent {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    orthProjVec u (orthProjVec u w) = orthProjVec u w := by
  rw [orthProjVec_def, inner_self_orthProjVec hu, zero_smul, sub_zero]

theorem orthProjVec_eq_self_of_inner_eq_zero {d : ℕ} {u w : EuclideanSpace ℝ (Fin d)}
    (h : ⟪u, w⟫_ℝ = 0) :
    orthProjVec u w = w := by
  simp [orthProjVec, h]

theorem eq_inner_smul_add_orthProjVec {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    w = ⟪u, w⟫_ℝ • u + orthProjVec u w := by
  simp [orthProjVec]

theorem norm_sq_eq_inner_sq_add_norm_orthProjVec_sq {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ^ 2 = ⟪u, w⟫_ℝ ^ 2 + ‖orthProjVec u w‖ ^ 2 := by
  have horth : ⟪⟪u, w⟫_ℝ • u, orthProjVec u w⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_self_orthProjVec hu]
    simp
  have hpyth := norm_add_sq_real (⟪u, w⟫_ℝ • u) (orthProjVec u w)
  rw [← eq_inner_smul_add_orthProjVec u w, horth, norm_smul, Real.norm_eq_abs, hu] at hpyth
  nlinarith [sq_abs ⟪u, w⟫_ℝ]

theorem norm_orthProjVec_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖orthProjVec u w‖ ≤ ‖w‖ := by
  have hsq := norm_sq_eq_inner_sq_add_norm_orthProjVec_sq hu w
  nlinarith [sq_nonneg ⟪u, w⟫_ℝ, norm_nonneg (orthProjVec u w), norm_nonneg w]

/-! ### CLV Projection ODE Right-Hand Side `f_J(u)` -/

/-- Right-hand side `f_J(u) = J u - ⟪u, J u⟫ u` of the covariant Lyapunov vector (CLV)
projection differential equation `u̇ = f_J(u)`. -/
noncomputable def clvRhs {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin J u - ⟪u, Matrix.toEuclideanLin J u⟫_ℝ • u

theorem clvRhs_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    clvRhs J u = Matrix.toEuclideanLin J u - ⟪u, Matrix.toEuclideanLin J u⟫_ℝ • u :=
  rfl

theorem clvRhs_eq_orthProjVec {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    clvRhs J u = orthProjVec u (Matrix.toEuclideanLin J u) :=
  rfl

theorem clvRhs_eq_sub_ile_smul {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    clvRhs J u = Matrix.toEuclideanLin J u - ile J u • u := by
  rw [clvRhs_def, ile_of_norm_eq_one J hu, real_inner_comm]

@[simp]
theorem clvRhs_zero {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    clvRhs J 0 = 0 := by
  simp [clvRhs]

theorem clvRhs_neg {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    clvRhs J (-u) = -clvRhs J u := by
  simp [clvRhs, map_neg, inner_neg_left, inner_neg_right, smul_neg, sub_eq_add_neg]
  abel

theorem inner_clvRhs_self {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪clvRhs J u, u⟫_ℝ = (1 - ‖u‖ ^ 2) * ⟪u, Matrix.toEuclideanLin J u⟫_ℝ := by
  simp only [clvRhs_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm (Matrix.toEuclideanLin J u) u]
  ring

theorem inner_clvRhs_self_of_norm_eq_one {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ⟪clvRhs J u, u⟫_ℝ = 0 := by
  rw [inner_clvRhs_self, hu]
  ring

/-! ### Unit-Sphere Norm Invariance -/

/-- Along any differentiable trajectory `u` satisfying `u̇(t) = f_{J(t)}(u(t))`, the squared-norm
deviation `‖u(t)‖ ^ 2 - 1` solves the homogeneous linear differential equation
`d/dt (‖u(t)‖ ^ 2 - 1) = -2 ⟪u(t), J(t) u(t)⟫ (‖u(t)‖ ^ 2 - 1)`. -/
theorem deriv_norm_sq_clvSolution {d : ℕ} {J : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : HasDerivAt u (clvRhs (J t) (u t)) t) :
    HasDerivAt (fun s ↦ ‖u s‖ ^ 2 - 1)
      (-2 * ⟪u t, Matrix.toEuclideanLin (J t) (u t)⟫_ℝ * (‖u t‖ ^ 2 - 1)) t := by
  have h1 := hu.norm_sq.sub_const (1 : ℝ)
  have hval : 2 * ⟪u t, clvRhs (J t) (u t)⟫_ℝ =
      -2 * ⟪u t, Matrix.toEuclideanLin (J t) (u t)⟫_ℝ * (‖u t‖ ^ 2 - 1) := by
    rw [real_inner_comm, inner_clvRhs_self]
    ring
  simpa [hval] using h1

/-- Unit-sphere invariance of the CLV equation (`d‖u(t)‖/dt = 0`, `u(t) ∈ S^{d-1}`):
if `J` is continuous and `u` solves `u̇(t) = f_{J(t)}(u(t))` everywhere with `‖u t₀‖ = 1`,
then `‖u t‖ = 1` for every `t : ℝ`. -/
theorem norm_eq_one_of_hasDerivAt_clvRhs {d : ℕ} {J : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hJ : Continuous J) {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ t, HasDerivAt u (clvRhs (J t) (u t)) t) {t₀ : ℝ} (ht₀ : ‖u t₀‖ = 1) (t : ℝ) :
    ‖u t‖ = 1 := by
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun s ↦ (hu s).continuousAt
  let L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hCLM : Continuous (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J s)) :=
    L.continuous_of_finiteDimensional.comp hJ
  have hJu_cont : Continuous (fun s ↦ Matrix.toEuclideanLin (J s) (u s)) := by
    have h1 := hCLM.clm_apply hu_cont
    have h2 : (fun s ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (J s)) (u s)) =
        fun s ↦ Matrix.toEuclideanLin (J s) (u s) := by
      ext s
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      rfl
    rw [h2] at h1
    convert h1
  let g : ℝ → ℝ := fun s ↦ 2 * ⟪u s, Matrix.toEuclideanLin (J s) (u s)⟫_ℝ
  have hg : Continuous g :=
    continuous_const.mul (hu_cont.inner hJu_cont)
  let Φ : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, g τ
  let h : ℝ → ℝ := fun s ↦ (‖u s‖ ^ 2 - 1) * Real.exp (Φ s)
  have hh : ∀ s, HasDerivAt h 0 s := by
    intro s
    have hΦ : HasDerivAt Φ (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ s)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hexp : HasDerivAt (fun τ ↦ Real.exp (Φ τ)) (Real.exp (Φ s) * g s) s :=
      hΦ.exp
    have hdiff : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2 - 1) (-g s * (‖u s‖ ^ 2 - 1)) s := by
      simpa [g] using deriv_norm_sq_clvSolution (hu s)
    have hmul : HasDerivAt (fun τ ↦ (‖u τ‖ ^ 2 - 1) * Real.exp (Φ τ))
        ((-g s * (‖u s‖ ^ 2 - 1)) * Real.exp (Φ s) +
          (‖u s‖ ^ 2 - 1) * (Real.exp (Φ s) * g s)) s :=
      hdiff.mul hexp
    have hzero : (-g s * (‖u s‖ ^ 2 - 1)) * Real.exp (Φ s) +
        (‖u s‖ ^ 2 - 1) * (Real.exp (Φ s) * g s) = 0 := by
      ring
    rw [hzero] at hmul
    exact hmul
  have hconst : h t = h t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hh s).differentiableAt) (fun s ↦ (hh s).deriv) t t₀
  have ht₀_zero : h t₀ = 0 := by
    simp [h, ht₀]
  rw [ht₀_zero] at hconst
  have hexp_ne : Real.exp (Φ t) ≠ 0 := (Real.exp_pos (Φ t)).ne'
  have hsq_sub : ‖u t‖ ^ 2 - 1 = 0 := (mul_eq_zero.mp hconst).resolve_right hexp_ne
  nlinarith [norm_nonneg (u t)]

/-! ### Derivation of the CLV Projection ODE from Normalized Variational Evolution -/

/-- Normalizing a non-vanishing solution `û` of the linear variational equation
`û̇(t) = J(t) û(t)` via `u(t) = ‖û(t)‖⁻¹ • û(t)` produces a unit-norm trajectory satisfying
the nonlinear CLV projection equation `u̇(t) = f_{J(t)}(u(t))`. -/
theorem hasDerivAt_normalize_variational {d : ℕ} {J : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {û : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hû : HasDerivAt û (Matrix.toEuclideanLin (J t) (û t)) t) (hne : û t ≠ 0) :
    ‖‖û t‖⁻¹ • û t‖ = 1 ∧
      HasDerivAt (fun s ↦ ‖û s‖⁻¹ • û s) (clvRhs (J t) (‖û t‖⁻¹ • û t)) t := by
  set r : ℝ := ‖û t‖
  set v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (J t) (û t)
  set α : ℝ := ⟪û t, v⟫_ℝ
  have hr_pos : 0 < r := norm_pos_iff.mpr hne
  have hr : r ≠ 0 := hr_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact inv_mul_cancel₀ hr
  · have hnorm_sq : HasDerivAt (fun s ↦ ‖û s‖ ^ 2) (2 * α) t := hû.norm_sq
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (‖û s‖ ^ 2))
        ((2 * α) / (2 * Real.sqrt (r ^ 2))) t :=
      hnorm_sq.sqrt (pow_ne_zero 2 hr)
    have hsqrt_eq : (fun s ↦ Real.sqrt (‖û s‖ ^ 2)) = fun s ↦ ‖û s‖ := by
      ext s
      exact Real.sqrt_sq (norm_nonneg (û s))
    have hsqrt_val : (2 * α) / (2 * Real.sqrt (r ^ 2)) = α / r := by
      rw [Real.sqrt_sq hr_pos.le]
      field_simp [hr]
    have hnorm : HasDerivAt (fun s ↦ ‖û s‖) (α / r) t := by
      rw [hsqrt_eq, hsqrt_val] at hsqrt
      exact hsqrt
    have hinv : HasDerivAt (fun s ↦ ‖û s‖⁻¹) (-(α / r) / r ^ 2) t :=
      hnorm.inv hr
    have hsmul : HasDerivAt (fun s ↦ ‖û s‖⁻¹ • û s)
        (‖û t‖⁻¹ • v + (-(α / r) / r ^ 2) • û t) t :=
      hinv.smul hû
    have hderiv_eq : r⁻¹ • v + (-(α / r) / r ^ 2) • û t =
        clvRhs (J t) (r⁻¹ • û t) := by
      rw [clvRhs_def, map_smul, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, r, v, α]
      rw [smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 1
      field_simp [hr]
    simpa [r, v, hderiv_eq] using hsmul

end Papers.arxiv_2604_12869
